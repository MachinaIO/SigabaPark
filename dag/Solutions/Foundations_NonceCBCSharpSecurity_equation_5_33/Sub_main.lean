import Definitions.Def_Foundations_NonceCBCSharpSecurity

open Foundations SigabaNeo Cslib Foundations.NonceSealTape Foundations.CBC Foundations.NonceCBCBlockHost Foundations.NonceCBCHybrids

theorem solution (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) (A : Machine 1) (Q : ℕ)
    (hQ : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (NonceCipher.paramsWord (NonceCBCKeyWire.params s F q E))) Q) :
    let p := NonceCBCKeyWire.params s F q E
    let M := NonceCBCCipher.impl s F q E L I B
    let J := CBCChain.impl E q L B
    ∃ (b d : Bool) (k : W), k.length=q.keyLen ∧
      let C := NonceCBCMaskHost.challenger p E q L k B b A
      let D := challenger p E J q.blockLen L d A
      C.cost≤NonceCBCMaskHost.workload p E q L A.time (B.machine BlockCipher.Alg.enc).cost A.cost ∧
      D.cost≤blockBudget p E q.blockLen L A.time (J.machine Cipher.Alg.enc).cost A.cost ∧
      |outputsOne (NonceCipher.ncpaExp p M false A)-outputsOne (NonceCipher.ncpaExp p M true A)|≤
        2*|outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)|+
        2*|bcAdv q B D|+2*((Q:ℝ)^2*(L:ℝ)^2)/2^q.blockLen := by
  exact NonceCBCSharpSecurity.bound s F q E L I B hf hc ho hk ml md A Q hQ
