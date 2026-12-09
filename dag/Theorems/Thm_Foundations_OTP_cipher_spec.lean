import Definitions.Def_Foundations_Impl_OTP

open SigabaNeo Foundations

theorem Foundations.OTP.cipher_spec (R : Registry) (secBits L : ℕ) :
    Spec (Cipher (OTP.params secBits L)) R (OTP.cipherSubmission R secBits L) := by
  sorry
