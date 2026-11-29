import Definitions.Def_Foundations_Impl_EtM

open SigabaNeo Foundations

theorem Foundations.EtM.cpaReduction_exists_poly (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig) (A : Machine 1), ∃ B : Machine 1,
      EtM.CPAReductionLaw secBits pE pM e mac A B ∧
        B.cost ≤ K * (Cipher.cost e + MAC.cost mac) ^ d * A.cost := by
  sorry
