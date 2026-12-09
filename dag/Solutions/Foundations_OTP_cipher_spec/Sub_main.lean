import Definitions.Def_Foundations_Impl_OTP
import Definitions.Def_Foundations_Cipher_Perfect
import Theorems.Thm_Foundations_OTP_shannonCipher_spec

open SigabaNeo Foundations

theorem solution (R : Registry) (secBits L : ℕ) :
    Spec (Cipher (OTP.params secBits L)) R (OTP.cipherSubmission R secBits L) := by
  have h := Foundations.OTP.shannonCipher_spec R secBits L
  have hc : Cipher.Correct (OTP.params secBits L) (OTP.impl secBits L) := by
    have := h.1 (0 : Fin 2) (fun d hd => by simp [OTP.shannonSubmission] at hd)
    simpa [ShannonCipher, OTP.shannonSubmission] using this
  have hp : Cipher.PerfectlySecure (OTP.params secBits L) (OTP.impl secBits L) := by
    have := h.1 (1 : Fin 2) (fun d hd => by simp [OTP.shannonSubmission] at hd)
    simpa [ShannonCipher, OTP.shannonSubmission] using this
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  swap
  · show Cipher.cost (OTP.impl secBits L) ≤ OTP.N secBits L
    rw [OTP.cost_impl]
  show (if i = 0 then Cipher.Correct (OTP.params secBits L) (OTP.impl secBits L)
    else Cipher.SemanticallySecure (OTP.params secBits L) (OTP.impl secBits L))
  split_ifs
  · exact hc
  · exact Cipher.semanticallySecure_of_perfectlySecure _ _ hp
