import Definitions.Def_Foundations_NoncePairReduction

namespace Foundations.NonceDerivedReduction
open SigabaNeo Cslib NonceMaskReduction NonceDerivedCipher

theorem bound (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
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
  dsimp only
  let p := params s F E
  let P := NoncePairReduction.program p 0 A
  let r := fun b => outputsOne (experiment p b (localCipher E J) (PRF.realFun F I) A)
  let i := fun b => outputsOne (experiment p b (localCipher E J) (PRF.idealFun F) A)
  have hr (b) : outputsOne (NonceCipher.ncpaExp p (impl s F E I J det) b A)=r b := by
    dsimp only [r,p]
    rw [derived,←real s F E I J det hf]
    unfold outputsOne prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hi (b) : outputsOne (MultiKeyProgramHybrid.localGame E J P b)=i b := by
    dsimp only [i,P,p]
    rw [derived,ideal s F E J hk]
    have drop0 : (List.drop 0 : List Bool → List Bool) = id := funext (fun _ => List.drop_zero)
    unfold MultiKeyProgramHybrid.localGame
    change outputsOne (ProbOracleComp.runWith (CPACipher.cpaOracle E (Cipher.cipherLaw E J) b) _ ()) = _
    simpa only [drop0,PMF.map_id] using
      NoncePairReduction.acceptance (params s F E) E rfl b 0 (Cipher.cipherLaw E J) A
  obtain ⟨j,hj⟩ := MultiKeyProgramHybrid.gap E J P A.time ht (NoncePairReduction.program_calls ..)
  rw [hi,hi] at hj
  rw [hr,hr]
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
  refine ⟨b,j,?_⟩
  have h₁ := abs_sub_le (r false) (i false) (r true)
  have h₂ := abs_sub_le (i false) (i true) (r true)
  rw [abs_sub_comm (i true) (r true)] at h₂
  change |r false-r true| ≤ 2*|r b-i b|+_
  linarith [m false,m true]

end Foundations.NonceDerivedReduction
