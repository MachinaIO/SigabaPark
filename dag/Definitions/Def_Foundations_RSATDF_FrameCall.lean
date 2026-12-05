import SigabaNeoStd.Machines.Prog.XFlat
import SigabaNeoStd.Machines.Prog.CoinFreeX
import SigabaNeoStd.Machines.Prog.BoundsT

/-!
# Calling an abstract tape program inside a framed program

Infrastructure for embedding the abstract programs of `RSATDF.PrimalityProg` and
`RSATDF.InvModProg` (known only through their bounds at a *uniform* length `L`) into the RSA
trapdoor machines, where other tapes (the coins) are much longer:

* **Coin-free semantics** (`denote_eq_run_flat_cf`, `law_eq_run_flat_cf`): a coin-free framed
  program denotes the point mass at the run of its flattening. The core's
  `XProg.denote_eq_run_flat` asks `NoGrow`, which an abstract program need not satisfy.
* **The cost of a framed call** (`timeBoundT_frame_le`, `lenBoundT_frame_le`): `frame e (prog P)`
  costs at most `timeBound P L` as soon as every framed tape has static bound `≤ L`, whatever the
  bounds of the other tapes; afterwards the framed tapes are bounded by `lenBound P L` and the
  others are unchanged.
* **The run of a framed call** (`run_flat_frame`): `P` acts on the framed tapes only.
-/

namespace SigabaNeo.Tape.XProg

open Prog

variable {k : ℕ}

theorem coinFree_flat : ∀ {k : ℕ} (p : XProg k), p.CoinFree → (flat p).CoinFree
  | _, prog _, h => h
  | _, frame e p, h => Prog.coinFree_mapP e (coinFree_flat p h)
  | _, seq p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    have h1 := coinFree_flat p h.1
    have h2 := coinFree_flat q h.2
    simp only [Prog.CoinFree] at h1 h2
    simp [flat, Prog.CoinFree, Prog.coinFreeB, h1, h2]
  | _, ifBlank i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    have h1 := coinFree_flat p h.1
    have h2 := coinFree_flat q h.2
    simp only [Prog.CoinFree] at h1 h2
    simp [flat, Prog.CoinFree, Prog.coinFreeB, h1, h2]
  | _, ifBit i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    have h1 := coinFree_flat p h.1
    have h2 := coinFree_flat q h.2
    simp only [Prog.CoinFree] at h1 h2
    simp [flat, Prog.CoinFree, Prog.coinFreeB, h1, h2]
  | _, loop i b, h => by
    have h1 := coinFree_flat b h
    simp only [Prog.CoinFree] at h1
    simp [flat, Prog.CoinFree, Prog.coinFreeB, h1]

/-- **A coin-free framed program denotes the run of its flattening.** -/
theorem denote_eq_run_flat_cf : ∀ {k : ℕ} (p : XProg k), p.CoinFree →
    ∀ s, p.denote s = pure (Prog.run (flat p) s)
  | _, prog p, h, s => Prog.denote_eq_run_of_coinFree p h s
  | _, frame e p, h, s => by
    rw [denote, denote_eq_run_flat_cf p h, map_pure, flat, run_map e.injective,
      embedF_eq_extend]
    rfl
  | _, seq p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, denote_eq_run_flat_cf p h.1, pure_bind, denote_eq_run_flat_cf q h.2]; rfl
  | _, ifBlank i p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, flat, run_ifBlank, denote_eq_run_flat_cf p h.1, denote_eq_run_flat_cf q h.2]
    split_ifs <;> rfl
  | _, ifBit i p q, h, s => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    rw [denote, flat, run_ifBit, denote_eq_run_flat_cf p h.1, denote_eq_run_flat_cf q h.2]
    simp only [head?_eq_some_true]
    split_ifs <;> rfl
  | _, loop i b, h, s => by
    have hb : b.CoinFree := h
    rw [denote, flat, run_loop]
    have : (fun t => denote b (tailAt i t)) = fun t => pure (Prog.run (flat b) (tailAt i t)) :=
      funext fun t => denote_eq_run_flat_cf b hb _
    rw [this]
    exact iterate_pure (fun t => Prog.run (flat b) (tailAt i t)) _ s

/-- **The law of a coin-free framed program** is the point mass at its flattening's run. -/
theorem law_eq_run_flat_cf (p : XProg k) (hp : p.CoinFree) (s : Store k) :
    p.law s = PMF.pure (Prog.run (flat p) s) := by
  rw [law, denote_eq_run_flat_cf p hp s, Cslib.ProbComp.eval_pure]

/-! ### Framed calls of an abstract program -/

/-- **The cost of a framed call**: at most the program's own bound at `L`, once every framed tape
is statically bounded by `L`. -/
theorem timeBoundT_frame_le {m : ℕ} (e : Fin m ↪ Fin k) (P : Prog m) (ℓ : Fin k → ℕ) (L : ℕ)
    (h : ∀ j, ℓ (e j) ≤ L) : timeBoundT (frame e (prog P)) ℓ ≤ Prog.timeBound P L := by
  rw [timeBoundT_frame]
  exact (Prog.timeBoundT_mono P (fun j => h j)).trans (Prog.timeBoundT_const_le P L)

/-- **The lengths after a framed call**: the framed tapes are bounded by `lenBound P L`, the
others keep their bounds. -/
theorem lenBoundT_frame_le {m : ℕ} (e : Fin m ↪ Fin k) (P : Prog m) (ℓ : Fin k → ℕ) (L : ℕ)
    (h : ∀ j, ℓ (e j) ≤ L) :
    lenBoundT (frame e (prog P)) ℓ ≤ embedF e ℓ (fun _ => Prog.lenBound P L) := by
  show embedF e ℓ (Prog.lenBoundT P (fun j => ℓ (e j))) ≤ _
  exact embedF_mono e le_rfl
    ((Prog.lenBoundT_mono P (fun j => h j)).trans (Prog.lenBoundT_const_le P L))

/-- **The run of a framed call**: `P` on the framed tapes, the others unchanged. -/
theorem run_flat_frame {m : ℕ} (e : Fin m ↪ Fin k) (P : Prog m) (s : Store k) :
    Prog.run (flat (frame e (prog P))) s = Function.extend e (Prog.run P (fun j => s (e j))) s :=
  run_map e.injective P s

theorem run_flat_frame_apply {m : ℕ} (e : Fin m ↪ Fin k) (P : Prog m) (s : Store k) (j : Fin m) :
    Prog.run (flat (frame e (prog P))) s (e j) = Prog.run P (fun j => s (e j)) j := by
  rw [run_flat_frame, e.injective.extend_apply]

theorem run_flat_frame_other {m : ℕ} (e : Fin m ↪ Fin k) (P : Prog m) (s : Store k) (t : Fin k)
    (ht : ∀ j, e j ≠ t) : Prog.run (flat (frame e (prog P))) s t = s t := by
  rw [run_flat_frame, Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => ht j hj)]

end SigabaNeo.Tape.XProg
