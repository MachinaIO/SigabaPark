import Definitions.Def_Foundations_RandomNonceSingleGame
import Definitions.Def_Foundations_MultiKeyUniform

namespace Foundations.RandomNonceNativeSecurity
open SigabaNeo Cslib
open RandomNonceChallenge (experiment)
open RandomNonceCipher (params)
open RandomNonceSingleGame (single adapter)
open CSM

noncomputable def prfBudget (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (T e a : ℕ) :=
  fixFactor (Cipher.paramsWord (params s F E)).length *
    (RedJointCost.factorFor 1 1 * (RandomNoncePRFMachine.work E T F.inLen F.outLen e)^20*a)

noncomputable def adapterBudget (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (T R a : ℕ) :=
  fixFactor (Cipher.paramsWord (params s F E)).length *
    (RedJointCost.factorFor 1 1*(RandomNonceExposeMachine.work E T F.inLen R)^20*a)

noncomputable def ssBudget (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (T R e a : ℕ) :=
  let d := adapterBudget s F E T R a
  MultiKeyFixedIndex.budget E d R e*d

theorem single_cost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (j : ℕ) :
    (single s F E J A j).cost≤ssBudget s F E A.time (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost A.cost := by
  let D := adapter s F E J A
  let R := (J.machine Cipher.Alg.enc).time
  let d := adapterBudget s F E A.time R A.cost
  have hc : D.cost≤d := RandomNonceExposeMachine.cost s F E R A
  have ht : D.time≤d := (show D.time≤D.cost from Nat.le_add_right ..).trans hc
  exact (MultiKeyFixedIndex.cost E J R j D).trans (Nat.mul_le_mul (MultiKeyUniform.mono _ _ _ ht) hc)

theorem bound (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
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
  dsimp only
  let r := fun b => outputsOne (experiment s F E J b A (PRF.realFun F I))
  let i := fun b => outputsOne (experiment s F E J b A (PRF.idealFun F))
  let l := fun b => outputsOne (MultiKeyProgramHybrid.localGame E J (RandomNonceExposeProgram.prog s F E A) b)
  let B := (A.time.choose 2 : ℝ)/(2^F.inLen)
  have gap (b) : |i b-l b|≤ B := by
    dsimp only [i,l]
    rw [RandomNonceChallenge.ideal,RandomNonceExposeProgram.endpoints,←RandomNonceReduction.fresh s F E J b A hk]
    exact RandomNonceOnline.online_bound .. 
  obtain ⟨j,hj⟩ := MultiKeyProgramHybrid.gap E J (RandomNonceExposeProgram.prog s F E A) A.time ht (RandomNonceExposeProgram.calls ..)
  rw [←RandomNonceChallenge.real s F E I J false A hf,←RandomNonceChallenge.real s F E I J true A hf]
  let b := decide (|r false-i false| ≤ |r true-i true|)
  have m (c : Bool) : |r c-i c| ≤ |r b-i b| := by
    by_cases h : |r false-i false| ≤ |r true-i true|
    · have eq : b=true := decide_eq_true h
      rw [eq]
      cases c
      · exact h
      · rfl
    · have eq : b=false := decide_eq_false h
      rw [eq]
      cases c
      · rfl
      · exact le_of_not_ge h
  refine ⟨b,j,RandomNoncePRFMachine.cost s F E J b A,single_cost s F E J A j,?_⟩
  have pr := RandomNoncePRFGame.actual s F E I J hf b A
  rw [pr.1,pr.2,RandomNonceSingleGame.experiment_eq s F E J A j false,RandomNonceSingleGame.experiment_eq s F E J A j true]
  change |r false-r true| ≤ 2*B+2*|r b-i b|+_
  have ab := abs_sub_le (r false) (i false) (r true)
  have bc := abs_sub_le (i false) (l false) (r true)
  have cd := abs_sub_le (l false) (l true) (r true)
  have de := abs_sub_le (l true) (i true) (r true)
  rw [abs_sub_comm (l true) (i true),abs_sub_comm (i true) (r true)] at de
  change |l false-l true|≤_ at hj
  linarith [m false,m true,gap false,gap true]

end Foundations.RandomNonceNativeSecurity
