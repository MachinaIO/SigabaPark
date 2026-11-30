import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem Foundations.CarterWegmanPoly.xpolyDUF_z2_spec (R : Registry) (K ℓ : ℕ)
    (hp : (2 ^ K - 1).Prime) :
    Spec (EpsDUF (CarterWegmanPoly.z2Params K ℓ)) R (CarterWegmanPoly.z2Submission R K ℓ) := by
  sorry
