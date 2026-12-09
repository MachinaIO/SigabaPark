import Definitions.Def_Foundations_RandomNonceReduction

open Foundations SigabaNeo Cslib Foundations.RandomNonceCipher Foundations.RandomNonceChallenge Foundations.RandomNonceReduction

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (A : Machine 1) (ht : 0<A.time) :
    let p := params s F E
    let M := RandomNonceCipher.impl s F E I J
    ∃ (b : Bool) (j : Fin A.time),
      |outputsOne (CPACipher.cpaExp p (Cipher.enc p M) false A)-outputsOne (CPACipher.cpaExp p (Cipher.enc p M) true A)| ≤
      2*((A.time.choose 2 : ℝ)/(2^F.inLen))+
      2*|outputsOne (experiment s F E J b A (PRF.realFun F I))-outputsOne (experiment s F E J b A (PRF.idealFun F))|+
      A.time*|outputsOne (MultiKeyProgramHybrid.oneGame E J (program s F E A) A.time j false)-
              outputsOne (MultiKeyProgramHybrid.oneGame E J (program s F E A) A.time j true)| := by
  exact RandomNonceReduction.bound s F E I J hf hk A ht
