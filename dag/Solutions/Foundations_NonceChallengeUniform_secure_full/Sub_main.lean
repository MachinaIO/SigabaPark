import Definitions.Def_Foundations_NonceChallengeUniform

open Foundations SigabaNeo Cslib Foundations.NonceDerivedCipher Foundations.NonceChallengeHost Foundations.NonceChallengeSecurity

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hw : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (det : (J.machine Cipher.Alg.enc).Deterministic)
    (hf : PRF.Secure F I) (he : Cipher.SemanticallySecure E J)
    (hprf : 36*2^s*budget (params s F E) E (2^s) F.outLen (J.machine Cipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hss : 9*2^s*(2^s)^2*ssBudget (params s F E) E (2^s) (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost (2^s)≤2^E.secBits) :
    NonceCipher.NCPASecure (params s F E) (NonceDerivedCipher.impl s F E I J det) := by
  exact NonceChallengeUniform.secure s F E I J hw hk det hf he hprf hss
