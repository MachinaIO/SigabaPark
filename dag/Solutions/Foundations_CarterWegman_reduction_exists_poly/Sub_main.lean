import Definitions.Def_Foundations_CW_RedCost

open SigabaNeo Foundations

theorem solution (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) :
    ∃ R e : ℕ, ∀ (hImpl : Impl UHF.sig) (A : Machine 1), ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A B ∧
        B.cost ≤ R * (UHF.cost hImpl + 1) ^ e * A.cost :=
  CWR.reduction_exists_poly pM pF hashKeyLen eps
