import Definitions.Def_Foundations_NonceDerivedReduction

open Foundations SigabaNeo Cslib Foundations.NonceDerivedCipher Foundations.NonceMaskReduction

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (det : (J.machine Cipher.Alg.enc).Deterministic)
    (A : Machine 1) (ht : 0<A.time) :
    let p := params s F E
    let M := impl s F E I J det
    let P := NoncePairReduction.program p 0 A
    ∃ (b : Bool) (j : Fin A.time),
      |outputsOne (NonceCipher.ncpaExp p M false A)-outputsOne (NonceCipher.ncpaExp p M true A)| ≤
      2*|outputsOne (experiment p b (localCipher E J) (PRF.realFun F I) A)-
         outputsOne (experiment p b (localCipher E J) (PRF.idealFun F) A)|+
      A.time*|outputsOne (MultiKeyProgramHybrid.oneGame E J P A.time j false)-
              outputsOne (MultiKeyProgramHybrid.oneGame E J P A.time j true)| := by
  exact NonceDerivedReduction.bound s F E I J hf hk det A ht
