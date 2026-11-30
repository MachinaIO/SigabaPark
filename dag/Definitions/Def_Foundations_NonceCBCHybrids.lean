import Definitions.Def_Foundations_NonceCBCGame
import Definitions.Def_Foundations_NonceCBCBlockHost

namespace Foundations.NonceCBCHybrids
open SigabaNeo Cslib Probability.PMF CBC
open NonceCBCBlockHost (adapter challenger)
open NonceSealTape (W)

theorem ideal (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params) (J : Impl Cipher.sig)
    (L : ℕ) (he : p.msgLens=E.msgLens)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) (b : Bool) (A : Machine 1) :
    outputsOne (BlockCipher.bcExp q (BlockCipher.idealPerm q) (challenger p E J q.blockLen L b A)) =
      ((gPerm E q.blockLen b (NoncePairReduction.program p q.blockLen A)) [true]).toReal := by
  let n := q.blockLen
  let D := adapter p E J n L A
  change outputsOne (BlockCipher.bcExp q (BlockCipher.idealPerm q) (CBCR.machB E b n L D))=_
  rw [outputsOne_ideal E q md D b _ (CBCR.reductionLaw_machB E b n L q rfl ml md D)]
  congr 2
  unfold gPerm
  apply congrArg _
  funext π
  have h := NonceCBCBlockHost.program_eq p E J n L A b (encLaw n (PRF.applyFun (⇑π))) he
    (NonceCBCBlockHost.length E n L _ (fun z _ => ⟨_,PRF.funWord_length _,rfl⟩) ml md) (Cipher.paramsWord E)
  rw [Machine.runWith,runWith_cpaOracle_applyFun,runWith_cpaOracle_applyFun] at h
  · simpa only [OracleComp.evalWith,D,n,PMF.map_comp,show Prod.fst ∘ (fun w : W => (w,())) = id from rfl,PMF.map_id] using h
  · exact md
  · exact md

noncomputable def blockBudget (p : NonceCipher.Params) (E : Cipher.Params) (n L T e a : ℕ) :=
  let R := (L+1)*n
  let d := NonceChallengeHost.budget p E T R e a
  (CBCR.RB E false n L+CBCR.RB E true n L)*(NonceCBCStrip.factor n d R*d)

theorem block_cost (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (n L : ℕ) (b : Bool) (A : Machine 1) :
    (challenger p E J n L b A).cost≤blockBudget p E n L A.time (J.machine Cipher.Alg.enc).cost A.cost := by
  let R := (L+1)*n
  let D := NonceChallengeHost.machine p E J R false false A
  let d := NonceChallengeHost.budget p E A.time R (J.machine Cipher.Alg.enc).cost A.cost
  have hc : D.cost≤d := NonceChallengeHost.cost p E J R false false A
  have ht : D.time≤d := (show D.time≤D.cost from Nat.le_add_right ..).trans hc
  have hm : NonceCBCStrip.factor n D.time R≤NonceCBCStrip.factor n d R := by
    dsimp only [NonceCBCStrip.factor,NonceCBCStrip.timeCap,NonceCBCStrip.count,RejectionForward.work,
      EncodedPRFForward.cap,MRoutine.queryTime]
    gcongr
  apply (CBCR.cost_machB_le E b n L _).trans
  apply Nat.mul_le_mul _ ((NonceCBCStrip.cost_le n R D).trans (Nat.mul_le_mul hm hc))
  cases b <;> omega

theorem bound (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) (A : Machine 1) :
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
        2*|bcAdv q B D|+2*((((L*A.time).choose 2*2+L*A.time*L:ℕ):ℝ)/2^q.blockLen) := by
  intro p M J
  let f := fun b => outputsOne (MaskedNonceCBC.game p q B (PRF.realFun F I) b A)
  let g := fun b => outputsOne (MaskedNonceCBC.game p q B (PRF.idealFun F) b A)
  let C := fun b => challenger p E J q.blockLen L b A
  let i := fun b => outputsOne (BlockCipher.bcExp q (BlockCipher.idealPerm q) (C b))
  have fr (b) : outputsOne (NonceCipher.ncpaExp p M b A)=f b := by
    rw [←NonceCBCGame.real s F q E L I B hf hc ho ml md];exact NonceChallengeSecurity.erase _ _
  have gr (b) : g b=outputsOne (BlockCipher.bcExp q (BlockCipher.realPerm q B) (C b)) :=
    NonceCBCBlockHost.real p E q F L B hc rfl ho hk rfl ml md b A
  have ii (b) : i b=_ := ideal p E q J L rfl ml md b A
  have stat := perm_diff_le E q.blockLen L ml (NoncePairReduction.program p q.blockLen A) (NoncePairReduction.program_calls ..)
  rw [←ii false,←ii true] at stat
  have maximal (v : Bool → ℝ) : ∃ b, ∀ c,v c≤v b := by
    by_cases h : v false≤v true
    · exact ⟨true,fun c => by cases c <;> first | exact h | rfl⟩
    · exact ⟨false,fun c => by cases c <;> first | rfl | exact le_of_not_ge h⟩
  obtain ⟨b,hb⟩ := maximal (fun b => |f b-g b|)
  obtain ⟨d,hd⟩ := maximal (fun d => |g d-i d|)
  obtain ⟨k,hk',hcost,hgap⟩ := NonceCBCMaskHost.gap p E q F L I B hc hf rfl ho ml md b A
  refine ⟨b,d,k,hk',hcost,block_cost ..,?_⟩
  rw [fr,fr]
  have cd : |bcAdv q B (C d)|=|g d-i d| := by rw [gr];rfl
  change _ ≤ _ + 2*|bcAdv q B (C d)|+_
  rw [cd]
  have ab := abs_sub_le (f false) (g false) (f true)
  have bc := abs_sub_le (g false) (i false) (f true)
  have ef := abs_sub_le (i false) (i true) (f true)
  have fg := abs_sub_le (i true) (g true) (f true)
  rw [abs_sub_comm (i true) (g true),abs_sub_comm (g true) (f true)] at fg
  change |f b-g b|≤_ at hgap
  linarith [hb false,hb true,hd false,hd true]

end Foundations.NonceCBCHybrids
