import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem Foundations.CarterWegmanPoly.xpolyDUF_zq_spec (R : Registry) (K ℓ : ℕ)
    (hp : (2 ^ K - 1).Prime) :
    Spec (EpsDUF (CarterWegmanPoly.zqParams K ℓ)) R (CarterWegmanPoly.zqSubmission R K ℓ) := by
  sorry
