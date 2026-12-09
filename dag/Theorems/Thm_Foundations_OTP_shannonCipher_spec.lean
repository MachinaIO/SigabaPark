import Definitions.Def_Foundations_Impl_OTP

open SigabaNeo Foundations

theorem Foundations.OTP.shannonCipher_spec (R : Registry) (secBits L : ℕ) :
    Spec (ShannonCipher (OTP.params secBits L)) R (OTP.shannonSubmission R secBits L) := by
  sorry
