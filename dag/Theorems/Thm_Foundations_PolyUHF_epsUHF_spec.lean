import Definitions.Def_Foundations_Impl_PolyUHF

open SigabaNeo Foundations

theorem Foundations.PolyUHF.epsUHF_spec (R : Registry) (K ℓ : ℕ) (hp : (2 ^ K - 1).Prime) :
    Spec (EpsUHF (PolyUHF.uhfParams K ℓ)) R (PolyUHF.uhfSubmission R K ℓ) := by
  sorry
