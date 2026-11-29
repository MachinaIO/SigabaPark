import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm Cslib.Probability

theorem solution
    {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    normalFormLaw C errLaw =
      ((PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind fun X =>
        (plainNormalLWE C errLaw).map fun U => shiftByCX C (X, U)) ∧
    Function.Bijective (shiftByCX (n := n) C) := by
  constructor
  · unfold normalFormLaw plainNormalLWE shiftByCX
    congr 1
    funext X
    simp only [_root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_apply]
    congr 1
    funext E
    congr 1
    refine Prod.ext rfl ?_
    rw [Matrix.neg_mul, sub_eq_add_neg, add_assoc]
  · refine ⟨?_, ?_⟩
    · rintro ⟨X1, Y1⟩ ⟨X2, Y2⟩ h
      simp only [shiftByCX, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hY⟩
      exact Prod.ext rfl (add_left_cancel hY)
    · rintro ⟨X, Y⟩
      refine ⟨(X, Y - C * X), ?_⟩
      refine Prod.ext rfl ?_
      change C * X + (Y - C * X) = Y
      abel
