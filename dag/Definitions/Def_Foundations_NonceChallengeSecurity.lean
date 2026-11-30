import Definitions.Def_Foundations_NonceChallengeSchedule
import Definitions.Def_Foundations_RandomNonceUniform

namespace Foundations.NonceChallengeSecurity
set_option maxHeartbeats 1600000
open SigabaNeo Cslib Probability.PMF NonceSealTape NonceDerivedCipher NonceChallengeHost NonceChallengeSchedule

noncomputable def ssBudget (p : NonceCipher.Params) (E : Cipher.Params) (T R e a : ℕ) :=
  let d := budget p E T R e a
  MultiKeyFixedIndex.budget E d R e*d

theorem single_cost (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (j : ℕ) :
    (single p E J A j).cost≤ssBudget p E A.time (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost A.cost := by
  let R := (J.machine Cipher.Alg.enc).time
  let D := machine p E J R false false A
  let d := budget p E A.time R (J.machine Cipher.Alg.enc).cost A.cost
  have hc : D.cost≤d := NonceChallengeHost.cost p E J R false false A
  have ht : D.time≤d := (show D.time≤D.cost from Nat.le_add_right ..).trans hc
  exact (MultiKeyFixedIndex.cost E J R j D).trans (Nat.mul_le_mul (MultiKeyUniform.mono _ _ _ ht) hc)

theorem erase {σ τ : Type} (μ : PMF (W × σ)) (f : σ → τ) :
    outputsOne (μ.map (fun z => (z.1,f z.2)))=outputsOne μ := by
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem bound (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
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
  dsimp only
  let p := params s F E
  let R := (J.machine Cipher.Alg.enc).time
  let P := program p R A
  let r := fun b => outputsOne (hybrid s F E J (PRF.realFun F I) b A)
  let i := fun b => outputsOne (hybrid s F E J (PRF.idealFun F) b A)
  have realEq (b) : outputsOne (NonceCipher.ncpaExp p (impl s F E I J det) b A)=r b := by
    rw [←real s F E I J det hf];exact erase _ (List.map (nonce F.inLen)) 
  have idealEq (b) : outputsOne (MultiKeyProgramHybrid.localGame E J P b)=i b := by
    have eq := NonceChallengeHost.pair s F E J A b
    rw [MultiKeyFixedGame.multi,NonceChallengeSchedule.run] at eq
    dsimp only [i]
    rw [ideal s F E J hk]
    change outputsOne (ProbOracleComp.runWith (CPACipher.cpaOracle E (Cipher.cipherLaw E J) b)
      (program (params s F E) (J.machine Cipher.Alg.enc).time A) ())=_
    rw [eq]
    exact erase _ (fun _ => ())
  have pr (b) : outputsOne (PRF.prfExp F (PRF.realFun F I) (machine p E J F.outLen true b A))=r b := by
    rw [prf]
    · exact erase _ (fun _ => ())
    · intro f h z hz k h'
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      exact (hf a z (BitString.length_of_mem_support_uniformList ha) hz k h').le
  have pi' (b) : outputsOne (PRF.prfExp F (PRF.idealFun F) (machine p E J F.outLen true b A))=i b := by
    rw [prf]
    · exact erase _ (fun _ => ())
    · intro f h z _ k h'
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      rw [(PMF.mem_support_pure_iff ..).mp h']
      exact (PRF.funWord_length _).le
  obtain ⟨j,hj⟩ := MultiKeyProgramHybrid.gap E J P A.time ht (calls p R A)
  rw [idealEq,idealEq,←single_game p E J A j false,←single_game p E J A j true] at hj
  let b := decide (|r false-i false| ≤ |r true-i true|)
  have best (c : Bool) : |r c-i c|≤|r b-i b| := by
    by_cases h : |r false-i false|≤|r true-i true|
    · rw [show b=true from decide_eq_true h];cases c
      · exact h
      · rfl
    · rw [show b=false from decide_eq_false h];cases c
      · rfl
      · exact le_of_not_ge h
  refine ⟨b,j,NonceChallengeHost.cost p E J F.outLen true b A,single_cost p E J A j,?_⟩
  rw [realEq,realEq,pr,pi']
  have ab := abs_sub_le (r false) (i false) (r true)
  have bc := abs_sub_le (i false) (i true) (r true)
  rw [abs_sub_comm (i true) (r true)] at bc
  linarith [best false,best true]

end Foundations.NonceChallengeSecurity
