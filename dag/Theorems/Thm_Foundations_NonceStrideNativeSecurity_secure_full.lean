import Definitions.Def_Foundations_NonceStrideNativeSecurity

open Foundations SigabaNeo Cslib Foundations.NonceCounterWire Foundations.NonceStrideChallenger

theorem Foundations.NonceStrideNativeSecurity.secure_full (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hw : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen) (hn : 2^v*L≤2^F.inLen)
    (ho : 0 < F.outLen) (hm : ∀ x,Cipher.IsMsg p x → x.length≤L*F.outLen) (hf : PRF.Secure F I)
    (level : 4*2^p.secBits*budget p F v L (2^p.secBits) (2^p.secBits)≤2^F.secBits) :
    NonceCipher.NCPASecure (params p v) (NonceStrideCipher.impl p F v L I) := by
  sorry
