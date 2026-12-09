import Definitions.Def_Foundations_Impl_Shamir

open SigabaNeo Foundations

theorem Foundations.Shamir.secretSharing_spec (R : Registry) (S : Shamir.Setup) :
    Spec (SecretSharing S.space S.params) R (S.submission R) := by
  sorry
