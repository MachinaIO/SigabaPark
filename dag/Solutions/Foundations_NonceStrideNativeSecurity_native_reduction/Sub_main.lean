import Definitions.Def_Foundations_NonceStrideNativeSecurity

open Foundations SigabaNeo Cslib Foundations.NonceCounterWire Foundations.NonceStrideChallenger

theorem solution (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (I : Impl PRF.sig)
    (hf : PRF.WellFormed F I) (hk : p.keyLen=F.keyLen)
    (hn : 2^v*L≤2^F.inLen) (ho : 0<F.outLen)
    (hm : ∀ x,Cipher.IsMsg p x → x.length≤L*F.outLen) (A : Machine 1) :
    let real := fun b => outputsOne (NonceCipher.ncpaExp (params p v) (NonceStrideCipher.impl p F v L I) b A)
    ∃ b, let C := machine p F v L b A
      C.cost≤budget p F v L A.time A.cost ∧ |real false-real true|≤
        2*|outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)| := by
  exact NonceStrideNativeSecurity.bound p F v L I hf hk hn ho hm A
