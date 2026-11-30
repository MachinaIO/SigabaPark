import Definitions.Def_Foundations_Impl_CarterWegman

open SigabaNeo Foundations

theorem Foundations.CarterWegman.impl_exists_poly (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) :
    ∃ C d : ℕ, ∀ (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig), ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl ∧
        MAC.cost impl ≤ C * (UHF.cost hImpl + PRF.cost fImpl) ^ d := by
  sorry
