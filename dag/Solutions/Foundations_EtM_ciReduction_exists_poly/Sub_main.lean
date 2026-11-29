import Definitions.Def_Foundations_EtM_RedCost

open SigabaNeo Foundations

theorem solution (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig) (A : Machine 1), ∃ B : Machine 1,
      EtM.CIReductionLaw secBits pE pM e mac A B ∧
        B.cost ≤ K * (Cipher.cost e + MAC.cost mac) ^ d * A.cost :=
  ⟨EtMR.KCI secBits pE pM, 6, fun e mac A => ⟨EtMR.machCI secBits pE pM e mac A,
    EtMR.ciReductionLaw_machCI secBits pE pM e mac A, EtMR.cost_machCI_le secBits pE pM e mac A⟩⟩
