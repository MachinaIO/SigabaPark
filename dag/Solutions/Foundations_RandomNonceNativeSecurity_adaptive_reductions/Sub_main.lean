import Definitions.Def_Foundations_RandomNonceNativeSecurity

open Foundations SigabaNeo Cslib Foundations.RandomNonceCipher Foundations.RandomNonceNativeSecurity Foundations.RandomNonceSingleGame

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (A : Machine 1) (ht : 0<A.time) :
    let p := params s F E
    let M := RandomNonceCipher.impl s F E I J
    ∃ (b : Bool) (j : Fin A.time),
      let B := RandomNoncePRFMachine.machine s F E J b A
      let C := single s F E J A j
      B.cost ≤ prfBudget s F E A.time (J.machine Cipher.Alg.enc).cost A.cost ∧
      C.cost ≤ ssBudget s F E A.time (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost A.cost ∧
      |outputsOne (CPACipher.cpaExp p (Cipher.enc p M) false A)-outputsOne (CPACipher.cpaExp p (Cipher.enc p M) true A)| ≤
      2*((A.time.choose 2 : ℝ)/(2^F.inLen))+
      2*|outputsOne (PRF.prfExp F (PRF.realFun F I) B)-outputsOne (PRF.prfExp F (PRF.idealFun F) B)|+
        A.time*|outputsOne (Cipher.ssExp E J false C)-outputsOne (Cipher.ssExp E J true C)| := by
  exact RandomNonceNativeSecurity.bound s F E I J hf hk A ht
