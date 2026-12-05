import Definitions.Def_Foundations_RSATDF_GenFin

/-!
# The RSA key generator machine: static bounds of the final part

* `HX_M_crude`, `HX_M_lfc`: a main program from bounds at most `L` (global bounds); a loop-free
  one costs at most `pcount (2 (L + pcount) + 5)` and grows the bounds by at most `pcount`;
  `HX_mul`: a placed `mulModP` keeps the bound `L` and costs at most `757 (L + 1)^3`.
* `HX_fin`: the final part from bounds `B` (with `W ≤ B` and `lenBound Q W ≤ B`): the inputs of `Q`
  are rebuilt with static bound exactly `W` (`lenBoundT_finA3`), so the call costs `Q`'s time
  bound at `W`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem lenBoundT_moveN {k : ℕ} {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (a : Fin k → ℕ),
    Prog.lenBoundT (NumberKit.moveN o x n) a ≤ Function.update a o (a o + n)
  | 0, a => by
    intro t; simp [NumberKit.moveN, Prog.nop, Prog.lenBoundT, Prim.lenT]
  | n + 1, a => by
    intro t
    have ih := lenBoundT_moveN hox n (Prim.lenT (.tail x) (Prim.lenT (.snocHead o x) a)) t
    show Prog.lenBoundT (NumberKit.moveN o x n) (Prim.lenT (.tail x) (Prim.lenT (.snocHead o x) a))
      t ≤ _
    refine ih.trans ?_
    simp only [Prim.lenT, Function.update_apply]
    by_cases h1 : t = o
    · subst h1; simp [hox]; omega
    · by_cases h2 : t = x
      · subst h2; simp [Ne.symm hox]
      · simp [h1, h2]

theorem lf_moveN' {k : ℕ} (o x : Fin k) : ∀ n, (NumberKit.moveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_moveN' o x n⟩

theorem pcount_moveN' {k : ℕ} (o x : Fin k) : ∀ n, pcount (NumberKit.moveN o x n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [NumberKit.moveN, pcount, pcount_moveN' o x n]; ring

theorem lf_frameMoveN' {k : ℕ} (o x : Fin k) : ∀ n, (NumberKit.frameMoveN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, lf_frameMoveN' o x n⟩

namespace Cfg

variable {c : Cfg}

/-- **A main program, by its global bounds.** -/
theorem HX_M_crude (p : Prog NM) {A : Fin NM → ℕ} {L : ℕ} (hA : ∀ j, A j ≤ L) :
    c.HX (c.M p) A (fun _ => Prog.lenBound p L) (Prog.timeBound p L) :=
  HX_M p ((Prog.lenBoundT_mono p (fun j => hA j)).trans (Prog.lenBoundT_const_le p L))
    (fun a ha => (Prog.timeBoundT_mono p (fun j => (ha j).trans (hA j))).trans
      (Prog.timeBoundT_const_le p L))

/-- **A loop-free main program, by its primitive count.** -/
theorem HX_M_lfc (p : Prog NM) (hp : p.LoopFree) {A : Fin NM → ℕ} {L : ℕ} (hA : ∀ j, A j ≤ L) :
    c.HX (c.M p) A (fun _ => L + pcount p) (pcount p * (2 * (L + pcount p) + 5)) :=
  HX_mono (HX_M_crude p hA) le_rfl (fun _ => lenBound_le_pcount p hp L)
    (timeBound_le_pcount p hp L)

/-- **A placed `mulModP`.** -/
theorem HX_mul {u : Fin 20 → Fin NM} {A : Fin NM → ℕ} {L : ℕ} (hA : ∀ j, A j ≤ L) :
    c.HX (c.M (Prog.map u ModArith.mulModP)) A (fun _ => L) (757 * (L + 1) ^ 3) := by
  have h := HX_M_crude (c := c) (Prog.map u ModArith.mulModP) hA
  rw [Prog.lenBound_map, Prog.timeBound_map, (ModArith.bounds_mulModP L).1] at h
  exact HX_mono h le_rfl le_rfl (ModArith.bounds_mulModP L).2.1

theorem lf_setFb (ℓ : ℕ) (fb : ℕ × ℕ) : (setFb ℓ fb).LoopFree :=
  ⟨trivial, Foundations.DHM.lf_emitW _ _, trivial, Foundations.DHM.lf_emitW _ _⟩

theorem lf_finA1 (ℓ W : ℕ) (fb : ℕ × ℕ) : (finA1 ℓ W fb).LoopFree :=
  ⟨⟨lf_setFb ℓ fb, lf_setFb ℓ fb, trivial⟩, trivial, Foundations.DHM.lf_emitW _ _, trivial,
    trivial, Foundations.DHM.lf_emitW _ _⟩

theorem lf_finA2 (ℓ W : ℕ) : (finA2 ℓ W).LoopFree :=
  ⟨trivial, trivial, trivial, trivial, Foundations.DHM.lf_emitW _ _, trivial, trivial, trivial,
    trivial⟩

theorem lf_finA3 (W : ℕ) (ew : List Bool) : (finA3 W ew).LoopFree :=
  ⟨trivial, Foundations.DHM.lf_emitW _ _, trivial, lf_moveN' _ _ _⟩

theorem lf_outP (ℓ W : ℕ) : (outP ℓ W).LoopFree :=
  ⟨trivial, lf_frameMoveN' _ _ _, Foundations.DHM.lf_emitW _ _, lf_frameMoveN' _ _ _,
    lf_frameMoveN' _ _ _, Foundations.DHM.lf_emitW _ _⟩

theorem lenBoundT_finA3 (W : ℕ) (ew : List Bool) (a : Fin NM → ℕ) :
    Prog.lenBoundT (finA3 W ew) a ≤
      Function.update (Function.update a rA1 ew.length) rA2 W := by
  intro t
  have h := lenBoundT_moveN (o := rA2) (x := rPHI) (by decide) W
    (Prim.lenT (.clear rA2) (Function.update (Function.update a rA1 0) rA1 (0 + ew.length))) t
  show Prog.lenBoundT (NumberKit.moveN rA2 rPHI W) (Prim.lenT (.clear rA2)
    (Prog.lenBoundT (NumberKit.emitW rA1 ew) (Prim.lenT (.clear rA1) a))) t ≤ _
  simp only [Prim.lenT, lenBoundT_emitW, Function.update_self] at h ⊢
  refine h.trans ?_
  simp only [Function.update_apply]
  have h12 : rA1 ≠ rA2 := by decide
  by_cases h1 : t = rA2
  · subst h1; simp [h12.symm]
  · by_cases h2 : t = rA1
    · subst h2; simp [h12]
    · simp [h1, h2]

/-- The time of the final part. -/
def tFin (c : Cfg) (ℓ W B : ℕ) (fb : ℕ × ℕ) (ew : List Bool) : ℕ :=
  let n1 := pcount (finA1 ℓ W fb)
  let n2 := pcount (finA2 ℓ W)
  let n4 := pcount (finA3 W ew)
  let n5 := pcount (outP ℓ W)
  let B3 := B + n1 + n2
  n1 * (2 * (B + n1) + 5) + 757 * (B + n1 + 1) ^ 3 + n2 * (2 * (B + n1 + n2) + 5) +
    757 * (B3 + 1) ^ 3 + n4 * (2 * (B3 + n4) + 5) +
    (2 * (2 * (B3 + 2) + 5) + Prog.timeBound c.Q W + (c.kQ + 3) * (2 * (B3 + (c.kQ + 3)) + 5)) +
    n5 * (2 * (B3 + n5) + 5)

/-- **The static bounds of the final part.** -/
theorem HX_fin {ℓ W B : ℕ} (fb : ℕ × ℕ) (ew : List Bool) (hew : ew.length = W) (hWB : W ≤ B)
    (hLQ : Prog.lenBound c.Q W ≤ B) :
    c.HX (c.fin ℓ W ew fb) (fun _ => B)
      (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + pcount (outP ℓ W))
      (c.tFin ℓ W B fb ew) := by
  have s1 := HX_M_lfc (c := c) (finA1 ℓ W fb) (lf_finA1 ℓ W fb) (A := fun _ => B) (L := B)
    (fun _ => le_rfl)
  have s2 := HX_mul (c := c) (u := uN) (A := fun _ => B + pcount (finA1 ℓ W fb))
    (L := B + pcount (finA1 ℓ W fb)) (fun _ => le_rfl)
  have s3 := HX_M_lfc (c := c) (finA2 ℓ W) (lf_finA2 ℓ W) (A := fun _ => B + pcount (finA1 ℓ W fb))
    (L := B + pcount (finA1 ℓ W fb)) (fun _ => le_rfl)
  have s4 := HX_mul (c := c) (u := uF)
    (A := fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W))
    (L := B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W)) (fun _ => le_rfl)
  have hA5B : ∀ j, Function.update (Function.update
      (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W)) rA1 W) rA2 W j ≤
        B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) := by
    intro j; simp only [Function.update_apply]; split_ifs <;> omega
  have s5 : c.HX (c.M (finA3 W ew)) (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W))
      (Function.update (Function.update
        (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W)) rA1 W) rA2 W)
      (pcount (finA3 W ew) * (2 * (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) +
        pcount (finA3 W ew)) + 5)) :=
    HX_M_lf _ (lf_finA3 W ew) (fun _ => le_rfl) (by
      have := lenBoundT_finA3 W ew (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W))
      rwa [hew] at this)
  have s6 := HX_callQ (c := c) (a1 := rA1) (a2 := rA2) (flag := rFQ) (out := rDO) (L := W)
    (B := B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W))
    (by simp (config := { decide := true }))
    (by rw [Function.update_self]) hA5B (by omega) (by omega)
  have s6' := HX_mono s6 le_rfl (B' := Function.update (Function.update
      (fun _ => B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W)) rA1 W) rA2 W) (by
    intro j
    by_cases h1 : j = rDO
    · subst h1; simp (config := { decide := true }) [Function.update_apply]; omega
    · by_cases h2 : j = rFQ
      · subst h2; simp (config := { decide := true }) [Function.update_apply]; omega
      · simp only [Function.update_apply, h1, h2, ite_false]; exact le_rfl) le_rfl
  have s7 := HX_M_lfc (c := c) (outP ℓ W) (lf_outP ℓ W) hA5B
  have := HX_seq s1 (HX_seq s2 (HX_seq s3 (HX_seq s4 (HX_seq s5 (HX_seq s6' s7)))))
  refine HX_mono this le_rfl (fun _ => by simp only []; omega) ?_
  simp only [tFin]; omega

end Cfg

end Foundations.RSATDF.Gen
