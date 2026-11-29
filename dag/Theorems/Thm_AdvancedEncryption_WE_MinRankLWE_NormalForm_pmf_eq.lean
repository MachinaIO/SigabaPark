import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm

theorem AdvancedEncryption.WE.MinRankLWE.NormalForm.pmf_eq
    {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    rawCipherLaw C errLaw = normalFormLaw C errLaw := by
  sorry
