import Definitions.Def_Foundations_RandomNonceChallenge
import Definitions.Def_Foundations_MultiKeyProgramHybrid

namespace Foundations.RandomNonceReduction
open SigabaNeo Cslib Probability.PMF MultiKeyChallenge
open RandomNonceOnline (Pair online respond)
open RandomNonceCipher (params)
open RandomNonceChallenge (experiment)

noncomputable def expose (E : Cipher.Params) (v : ℕ) (q : Query) : Program Word :=
  if (pair E q).isSome then do
    let z ← ProbOracleComp.sample (BitString.sampleList v)
    let c ← ProbOracleComp.query q
    return encodeTuple [z,c]
  else pure []

noncomputable def program (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (A : Machine 1) : Program Word :=
  OracleComp.interpret (OracleComp.sumHandler (fun j => ProbOracleComp.sample (ProbComp.unifFin j))
    (expose E F.inLen)) (A.machine.runOracle A.time (Cipher.paramsWord (params s F E)))

theorem calls (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (program s F E A) A.time := by
  apply (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (Cipher.paramsWord (params s F E))).1.interpret
  rintro (j|q)
  · exact ProbOracleComp.IsQueryBounded.sample _
  · change ProbOracleComp.IsQueryBounded (expose E F.inLen q) 1
    unfold expose
    split
    · refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m := 1) (fun z => ?_)
      exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m := 0) (fun c => .pure _ _)
    · exact .pure _ _

theorem fresh (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool) (A : Machine 1)
    (hk : F.outLen=E.keyLen) :
    online (uniformOfFintype (Pair F.inLen F.outLen)) (respond E J F.inLen F.outLen b) A (Cipher.paramsWord (params s F E)) =
      MultiKeyProgramHybrid.localGame E J (program s F E A) b := by
  unfold MultiKeyProgramHybrid.localGame program online Machine.runWith
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  congr 1
  funext q st
  cases st
  rw [←uniformOfFintype_prod,PMF.bind_bind]
  simp only [respond,expose,←MultiKeyProgramHybrid.pair_msg E b q]
  cases h : pair E q with
  | none => simp [ProbOracleComp.runWith_pure]
  | some xy =>
    simp only [Option.map_some,Option.isSome_some,ite_true,PMF.bind_map,Function.comp_def,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,BitString.eval_sampleList,ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure,PMF.pure_bind,MultiKeyProgramHybrid.step,CPACipher.cpaOracle,
      ←MultiKeyProgramHybrid.pair_msg E b q,h,PMF.map_bind]
    have hu : uniformWord E.keyLen = (uniformOfFintype (BitString F.outLen)).map PRF.funWord := by rw [hk];rfl
    simp only [Cipher.cipherLaw,hu,PMF.bind_map,PMF.bind_bind,Function.comp_def]
    change (uniformOfFintype (BitString F.inLen)).bind _ =
      (((uniformOfFintype (BitString F.inLen)).map PRF.funWord).bind _)
    rw [PMF.bind_map]
    simp [Function.comp_def,←PMF.bind_pure_comp]

theorem bound (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hf : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (A : Machine 1) (ht : 0<A.time) :
    let p := params s F E
    let M := RandomNonceCipher.impl s F E I J
    ∃ (b : Bool) (j : Fin A.time),
      |outputsOne (CPACipher.cpaExp p (Cipher.enc p M) false A)-outputsOne (CPACipher.cpaExp p (Cipher.enc p M) true A)| ≤
      2*((A.time.choose 2 : ℝ)/(2^F.inLen))+
      2*|outputsOne (experiment s F E J b A (PRF.realFun F I))-outputsOne (experiment s F E J b A (PRF.idealFun F))|+
      A.time*|outputsOne (MultiKeyProgramHybrid.oneGame E J (program s F E A) A.time j false)-
              outputsOne (MultiKeyProgramHybrid.oneGame E J (program s F E A) A.time j true)| := by
  dsimp only
  let r := fun b => outputsOne (experiment s F E J b A (PRF.realFun F I))
  let i := fun b => outputsOne (experiment s F E J b A (PRF.idealFun F))
  let l := fun b => outputsOne (MultiKeyProgramHybrid.localGame E J (program s F E A) b)
  let B := (A.time.choose 2 : ℝ)/(2^F.inLen)
  have gap (b) : |i b-l b|≤ B := by
    dsimp only [i,l]
    rw [RandomNonceChallenge.ideal,←fresh s F E J b A hk]
    exact RandomNonceOnline.online_bound .. 
  obtain ⟨j,hj⟩ := MultiKeyProgramHybrid.gap E J (program s F E A) A.time ht (calls ..)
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
  refine ⟨b,j,?_⟩
  change |r false-r true| ≤ 2*B+2*|r b-i b|+_
  have ab := abs_sub_le (r false) (i false) (r true)
  have bc := abs_sub_le (i false) (l false) (r true)
  have cd := abs_sub_le (l false) (l true) (r true)
  have de := abs_sub_le (l true) (i true) (r true)
  rw [abs_sub_comm (l true) (i true),abs_sub_comm (i true) (r true)] at de
  change |l false-l true|≤_ at hj
  linarith [m false,m true,gap false,gap true]

end Foundations.RandomNonceReduction
