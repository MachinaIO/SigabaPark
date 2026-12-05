import Definitions.Def_Foundations_Impl_CarterWegman

open SigabaNeo Foundations

theorem Foundations.CarterWegman.reduction_exists_poly (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) :
    ∃ R e : ℕ, ∀ (hImpl : Impl UHF.sig) (A : Machine 1), ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A B ∧
        B.cost ≤ R * (UHF.cost hImpl + 1) ^ e * A.cost := by
  sorry
