import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm Cslib.Probability

theorem AdvancedEncryption.WE.MinRankLWE.NormalForm.hop2_bijection
    {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    normalFormLaw C errLaw =
      ((PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind fun X =>
        (plainNormalLWE C errLaw).map fun U => shiftByCX C (X, U)) ∧
    Function.Bijective (shiftByCX (n := n) C) := by
  sorry
