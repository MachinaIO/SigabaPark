import Definitions.Def_Foundations_RandomNonceUniform

open Foundations SigabaNeo Cslib Foundations.RandomNonceCipher Foundations.RandomNonceNativeSecurity

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hw : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (hf : PRF.Secure F I) (he : Cipher.SemanticallySecure E J)
    (hbirthday : 9*(2:ℝ)^s*(2*(((2^s : ℕ).choose 2 : ℝ)/(2^F.inLen)))^2≤1)
    (hprf : 36*2^s*prfBudget s F E (2^s) (J.machine Cipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hss : 9*2^s*(2^s)^2*ssBudget s F E (2^s) (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost (2^s)≤2^E.secBits) :
    CPACipher.CPASecure (params s F E) (RandomNonceCipher.impl s F E I J) := by
  exact RandomNonceUniform.secure s F E I J hw hk hf he hbirthday hprf hss
