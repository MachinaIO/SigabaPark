import Definitions.Def_Foundations_RandomNonceExposeMachine
import Definitions.Def_Foundations_RandomNonceReduction

namespace Foundations.RandomNonceExposeProgram
open SigabaNeo Cslib Probability.PMF MultiKeyChallenge RandomNonceExposeMachine

noncomputable def handle (E : Cipher.Params) (v : ℕ) (q : Query) : Program Word := do
  let z ← ProbOracleComp.sample (BitString.sampleList v)
  let c ← ProbOracleComp.query q
  return response E q.2 c z

noncomputable def prog (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (A : Machine 1) : Program Word :=
  OracleComp.interpret (OracleComp.sumHandler (fun j => ProbOracleComp.sample (ProbComp.unifFin j)) (handle E F.inLen))
    (A.machine.runOracle A.time (Cipher.paramsWord (RandomNonceCipher.params s F E)))

theorem calls (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (prog s F E A) A.time := by
  apply (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time _).1.interpret
  rintro (j|q)
  · exact ProbOracleComp.IsQueryBounded.sample _
  · change ProbOracleComp.IsQueryBounded (handle E F.inLen q) 1
    exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=1) (fun _ =>
      OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m:=0) (fun _ => .pure _ _))

theorem run {σ : Type} (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (R : ℕ) (A : Machine 1)
    (O : Query → StateT σ PMF Word) (hR : ∀ q t,∀ z∈(O q t).support,z.1.length≤R) (u : σ) (x : Word) :
    (machine s F E R A).runWith O x u=ProbOracleComp.runWith O (prog s F E A) u := by
  rw [machine,Machine.runWith_fixInput,RandomNonceExposeMachine.run,prog,ProbOracleComp.runWith_interpret_sumHandler]
  apply ProbOracleComp.runWith_map_state _ _ Prod.snd
  rintro q ⟨⟨⟩,t⟩
  simp only [joint,PMF.map_bind,PMF.map_comp,Function.comp_def,handle,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample,BitString.eval_sampleList,PMF.bind_map,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,PMF.bind_pure_comp]
  apply congrArg (PMF.bind (uniformWord F.inLen))
  funext z
  apply map_congr_on_support
  rintro ⟨a,t'⟩ ha
  simp [Function.comp_def,List.take_of_length_le (hR q t _ ha)]

theorem endpoints (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool) (A : Machine 1) :
    MultiKeyProgramHybrid.localGame E J (prog s F E A) b =
      MultiKeyProgramHybrid.localGame E J (RandomNonceReduction.program s F E A) b := by
  unfold MultiKeyProgramHybrid.localGame prog RandomNonceReduction.program
  rw [ProbOracleComp.runWith_interpret_sumHandler,ProbOracleComp.runWith_interpret_sumHandler]
  congr 1
  funext q t
  cases t
  have eq₁ := MultiKeyProgramHybrid.pair_msg E false q
  have eq₂ := MultiKeyProgramHybrid.pair_msg E b q
  cases h : pair E q with
  | none =>
    simp [handle,RandomNonceReduction.expose,h,MultiKeyProgramHybrid.step,CPACipher.cpaOracle,response,
      ←eq₁,←eq₂,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,
      EtMM.flagW,RandomNonceResponseTape.publish,BitString.eval_sampleList,PMF.bind_map,Function.comp_def]
  | some xy =>
    simp [handle,RandomNonceReduction.expose,h,MultiKeyProgramHybrid.step,CPACipher.cpaOracle,response,
      ←eq₁,←eq₂,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,
      EtMM.flagW,RandomNonceResponseTape.publish,BitString.eval_sampleList,PMF.bind_map,Function.comp_def]

end Foundations.RandomNonceExposeProgram
