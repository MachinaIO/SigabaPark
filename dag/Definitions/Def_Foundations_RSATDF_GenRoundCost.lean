import Definitions.Def_Foundations_RSATDF_GenRound

/-!
# The RSA key generator machine: the static bounds of a scan round

Per-tape length bounds of the main programs of a round (`lenBoundT_buildC`: the candidate has
static bound exactly `ℓ` once `C` is cleared first; `lenBoundT_buildA`: the inputs of `Q` have
static bound `W`), and `HX_body`: a round keeps every main register below `B` and costs at most
`tBody`, which charges the calls of `P` and `Q` their time bounds at `ℓ` and `W` only.
`HX_scan`: the scan loop with a counter below `B`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem lenBoundT_emitW {k : ℕ} (o : Fin k) : ∀ (w : List Bool) (a : Fin k → ℕ),
    Prog.lenBoundT (NumberKit.emitW o w) a = Function.update a o (a o + w.length)
  | [], a => by funext t; simp [NumberKit.emitW, Prog.nop, Prog.lenBoundT, Prim.lenT]
  | b :: w, a => by
    rw [NumberKit.emitW, Prog.lenBoundT, lenBoundT_emitW o w]
    simp only [Prog.lenBoundT, Prim.lenT, Function.update_self, Function.update_idem,
      List.length_cons]
    congr 1; ring

theorem lenBoundT_chunk : ∀ (n : ℕ) (a : Fin NM → ℕ),
    Prog.lenBoundT (chunk n) a ≤ Function.update a rC (a rC + n + 1)
  | 0, a => by simp [chunk, Prog.lenBoundT, Prim.lenT]
  | n + 1, a => by
    intro t
    have ih := lenBoundT_chunk n (Prim.lenT (.tail rR) (Prim.lenT (.snocHead rC rR) a)) t
    show Prog.lenBoundT (chunk n) (Prim.lenT (.tail rR) (Prim.lenT (.snocHead rC rR) a)) t ≤ _
    refine ih.trans ?_
    have hCR : rC ≠ rR := by decide
    simp only [Prim.lenT, Function.update_apply]
    by_cases h1 : t = rC
    · subst h1; simp [hCR]; omega
    · by_cases h2 : t = rR
      · subst h2; simp [hCR.symm]
      · simp [h1, h2]

theorem lenBoundT_buildC (m : ℕ) (a : Fin NM → ℕ) :
    Prog.lenBoundT (buildC m) a ≤ Function.update a rC (m + 1) := by
  intro t
  have := lenBoundT_chunk m (Function.update a rC 0) t
  simp only [buildC, Prog.lenBoundT, Prim.lenT] at this ⊢
  refine this.trans ?_
  simp only [Function.update_apply]
  split_ifs <;> omega

theorem lenBoundT_buildA (ℓ W : ℕ) (ew : List Bool) (a : Fin NM → ℕ) :
    Prog.lenBoundT (buildA ℓ W ew) a ≤
      Function.update (Function.update a rA1 ew.length) rA2 (a rC - 1 + 1 + (W - ℓ)) := by
  intro t
  simp only [buildA, Prog.lenBoundT, Prim.lenT, lenBoundT_emitW, List.length_replicate]
  simp only [Function.update_apply, rA1, rA2, rC]
  split_ifs <;> simp_all

theorem lenBoundT_post {FD RES CMP : Fin NM} {B : ℕ} (hB : 1 ≤ B) (a : Fin NM → ℕ)
    (ha : ∀ t, a t ≤ B) (t : Fin NM) : Prog.lenBoundT (post FD RES CMP) a t ≤ B := by
  simp only [post, setRes, nop, Prog.lenBoundT, Prim.lenT, lenBoundT_clears]
  simp only [Function.update_apply]
  split_ifs <;> simp_all [max_le_iff] <;> split_ifs <;> simp_all

namespace Cfg

variable (c : Cfg)

/-- The time of a round. -/
def tBody (ℓ W B : ℕ) : ℕ :=
  (2 * ℓ) * (2 * (B + 2 * ℓ) + 5) +
    ((2 * B + 3) + Prog.timeBound c.P ℓ + (c.kP + 2) * (2 * (B + (c.kP + 2)) + 5)) +
    (2 * W + 7) * (2 * (B + (2 * W + 7)) + 5) +
    (2 * (2 * (B + 2) + 5) + Prog.timeBound c.Q W + (c.kQ + 3) * (2 * (B + (c.kQ + 3)) + 5)) +
    20 * (2 * (B + 20) + 5)

theorem lf_time_mono {p q B : ℕ} (h : p ≤ q) : p * (2 * (B + p) + 5) ≤ q * (2 * (B + q) + 5) :=
  Nat.mul_le_mul h (by omega)

/-- **The static bounds of a round.** -/
theorem HX_body {ℓ W B : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W)
    (hew : ew.length = W) (hWB : W ≤ B) (hLP : Prog.lenBound c.P ℓ ≤ B)
    (hLQ : Prog.lenBound c.Q W ≤ B) :
    c.HX (c.body ℓ W ew FD RES CMP) (fun _ => B) (fun _ => B) (c.tBody ℓ W B) := by
  have hB1 : 1 ≤ B := by omega
  set A1 : Fin NM → ℕ := Function.update (fun _ => B) rC ℓ with hA1
  have hA1B : ∀ j, A1 j ≤ B := by
    intro j; rw [hA1, Function.update_apply]; split_ifs <;> omega
  set A3 : Fin NM → ℕ := Function.update (Function.update A1 rA1 W) rA2 W with hA3
  have hA3B : ∀ j, A3 j ≤ B := by
    intro j; rw [hA3]; simp only [Function.update_apply]; split_ifs <;> simp_all <;> omega
  -- building the candidate
  have s1 : c.HX (c.M (buildC (ℓ - 1))) (fun _ => B) A1 ((2 * ℓ) * (2 * (B + 2 * ℓ) + 5)) := by
    refine HX_mono (HX_M_lf (buildC (ℓ - 1)) ⟨trivial, lf_chunk _⟩ (B := B) (fun _ => le_rfl)
      ((lenBoundT_buildC _ _).trans ?_)) le_rfl le_rfl ?_
    · rw [hA1, show ℓ - 1 + 1 = ℓ by omega]
    · apply lf_time_mono; simp only [buildC, pcount, pcount_chunk]; omega
  -- the call of `P`
  have s2 : c.HX (c.callP rC rFP) A1 A1
      ((2 * B + 3) + Prog.timeBound c.P ℓ + (c.kP + 2) * (2 * (B + (c.kP + 2)) + 5)) := by
    refine HX_mono (HX_callP (by rw [hA1, Function.update_self]) hA1B (by omega) hLP)
      le_rfl ?_ le_rfl
    intro j; simp only [Function.update_apply]; split_ifs with h
    · subst h; rw [hA1, Function.update_of_ne (by decide)]; exact hLP
    · exact le_rfl
  -- the inputs of `Q`
  have s3 : c.HX (c.M (buildA ℓ W ew)) A1 A3 ((2 * W + 7) * (2 * (B + (2 * W + 7)) + 5)) := by
    refine HX_mono (HX_M_lf _ (lf_buildA ℓ W ew) hA1B ((lenBoundT_buildA ℓ W ew A1).trans ?_))
      le_rfl le_rfl ?_
    · intro j
      rw [hA3, hew, show A1 rC = ℓ by rw [hA1, Function.update_self],
        show ℓ - 1 + 1 + (W - ℓ) = W by omega]
    · apply lf_time_mono; rw [pcount_buildA]; omega
  -- the call of `Q`
  have s4 : c.HX (c.callQ rA1 rA2 rFQ rDO) A3 A3
      (2 * (2 * (B + 2) + 5) + Prog.timeBound c.Q W + (c.kQ + 3) * (2 * (B + (c.kQ + 3)) + 5)) := by
    refine HX_mono (HX_callQ (by rw [hA3]; simp (config := { decide := true }) [Function.update_apply])
      (by rw [hA3, Function.update_self]) hA3B hWB hLQ) le_rfl ?_ le_rfl
    intro j; simp only [Function.update_apply]; split_ifs with h h'
    · subst h; refine hLQ.trans (le_of_eq ?_); rw [hA3, hA1]
      simp (config := { decide := true }) [Function.update_apply]
    · subst h'; refine hLQ.trans (le_of_eq ?_); rw [hA3, hA1]
      simp (config := { decide := true }) [Function.update_apply]
    · exact le_rfl
  -- the end of the round
  have s5 : c.HX (c.M (post FD RES CMP)) A3 (fun _ => B) (20 * (2 * (B + 20) + 5)) := by
    have := HX_M_lf (c := c) (post FD RES CMP) (lf_post FD RES CMP) hA3B
      (A' := fun _ => B) (fun t => lenBoundT_post hB1 A3 hA3B t)
    rwa [pcount_post] at this
  have := HX_seq (HX_mono s1 le_rfl le_rfl le_rfl) (HX_seq s2 (HX_seq s3 (HX_seq s4 s5)))
  refine HX_mono this le_rfl le_rfl ?_
  unfold tBody; omega

/-- The scan loop. -/
def scan (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) : XProg c.K :=
  .loop (c.eM rCT) (c.body ℓ W ew FD RES CMP)

/-- **The static bounds of a scan.** -/
theorem HX_scan {ℓ W B : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W)
    (hew : ew.length = W) (hWB : W ≤ B) (hLP : Prog.lenBound c.P ℓ ≤ B)
    (hLQ : Prog.lenBound c.Q W ≤ B) :
    c.HX (c.scan ℓ W ew FD RES CMP) (fun _ => B) (fun _ => B)
      (B * (2 * B + 3 + c.tBody ℓ W B + 1) + 2) :=
  HX_loop rCT (c.HX_body ew hℓ hℓW hew hWB hLP hLQ) (fun _ => le_rfl)

end Cfg

end Foundations.RSATDF.Gen
