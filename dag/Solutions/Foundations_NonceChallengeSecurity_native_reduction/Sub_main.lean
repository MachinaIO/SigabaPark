import Definitions.Def_Foundations_NonceChallengeSecurity

open Foundations SigabaNeo Cslib Foundations.NonceDerivedCipher Foundations.NonceChallengeHost Foundations.NonceChallengeSchedule Foundations.NonceChallengeSecurity

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (det : (J.machine Cipher.Alg.enc).Deterministic)
    (A : Machine 1) (ht : 0<A.time) :
    let p := params s F E
    ∃ (b : Bool) (j : Fin A.time),
      let B := machine p E J F.outLen true b A
      let C := single p E J A j
      B.cost ≤ budget p E A.time F.outLen (J.machine Cipher.Alg.enc).cost A.cost ∧
      C.cost ≤ ssBudget p E A.time (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost A.cost ∧
      |outputsOne (NonceCipher.ncpaExp p (impl s F E I J det) false A)-outputsOne (NonceCipher.ncpaExp p (impl s F E I J det) true A)| ≤
      2*|outputsOne (PRF.prfExp F (PRF.realFun F I) B)-outputsOne (PRF.prfExp F (PRF.idealFun F) B)|+
      A.time*|outputsOne (Cipher.ssExp E J false C)-outputsOne (Cipher.ssExp E J true C)| := by
  exact NonceChallengeSecurity.bound s F E I J hf hk det A ht
