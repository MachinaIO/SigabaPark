import Definitions.Def_Foundations_NMAC_PairPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-! # The observation bound for a prefix-free PRF adversary

Truncating every answer and every cached value to the adversary's clock
preserves the output law. -/

namespace Foundations.NMAC.PairPrefix

open SigabaNeo Cslib Turing Turing.MultiTapeMachine

def shortTable (T : ℕ) (st : VTab) : VTab := st.map fun e => (e.1,e.2.take T)

theorem pf_take (p : PrefixFreePRF.Params) (g : List (List Bool) → List Bool) (T : ℕ)
    (q : Fin 1 × List Bool) (st : VTab) :
    ((PrefixFreePRF.pfOracle p (fun xs => PMF.pure (g xs)) q st).map
      (fun e => (e.1.take T,shortTable T e.2))) =
      PrefixFreePRF.pfOracle p (fun xs => PMF.pure ((g xs).take T)) q (shortTable T st) := by
  classical
  unfold PrefixFreePRF.pfOracle shortTable
  cases hd : decodeBy PrefixFreePRF.tupleEmb q.2 with
  | none => simp
  | some xs =>
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.find?_map, Function.comp_def]
    split <;> rename_i h
    · cases hh : st.find? (fun e => decide (e.1 = xs)) <;> simp [hh]
    · simp

abbrev QSpec := fun (_ : Fin 1 × List Bool) => List Bool

noncomputable def truncateCall (T : ℕ) (q : Fin 1 × List Bool) : ProbOracleComp QSpec (List Bool) :=
  List.take T <$> ProbOracleComp.query q

noncomputable def finiteProgram (A : Machine 1) (x : List Bool) : ProbOracleComp QSpec (List Bool) :=
  A.machine.finiteRunFrom (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op,word)) A.time (FiniteConfig.init A.machine.initial x)

theorem simulate_finite (A : Machine 1) (x : List Bool) :
    ProbOracleComp.simulate (truncateCall A.time) (finiteProgram A x) = A.machine.runOracle A.time x := by
  rw [← MultiTapePTM.finiteRunFrom_take_runOracle]
  unfold finiteProgram MultiTapeMachine.finiteRunFrom
  rw [ProbOracleComp.simulate_map]
  congr 1
  unfold ProbOracleComp.simulate
  rw [OracleComp.interpret_iterate]
  congr 1
  funext cfg
  change ProbOracleComp.simulate _ (MultiTapeMachine.finiteStep _ _ _ cfg) = _
  unfold MultiTapeMachine.finiteStep
  cases cfg.tapes.state with
  | none => rfl
  | some s =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample]
    congr 1
    funext act
    cases act <;> simp [truncateCall]

theorem pf_observation (p : PrefixFreePRF.Params) (g : List (List Bool) → List Bool)
    (A : Machine 1) (x : List Bool) :
    (A.runWith (PrefixFreePRF.pfOracle p (fun xs => PMF.pure (g xs))) x []).map Prod.fst =
      (ProbOracleComp.runWith (PrefixFreePRF.pfOracle p (fun xs => PMF.pure ((g xs).take A.time)))
        (finiteProgram A x) []).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_response_state (spec := QSpec) (spec' := QSpec)
    (fun _ => List.take A.time) _ _ (shortTable A.time) (pf_take p g A.time) (finiteProgram A x) []
  change (ProbOracleComp.runWith _ (ProbOracleComp.simulate (truncateCall A.time) _) []).map _ = _ at h
  rw [simulate_finite] at h
  have hh := congrArg (PMF.map Prod.fst) h
  simpa only [PMF.map_comp,Function.comp_def,Machine.runWith,shortTable,List.map_nil] using hh

theorem pf_replies_eq (p : PrefixFreePRF.Params) (B : Machine 1) (x : List Bool) :
    (B.runWith (PrefixFreePRF.pfOracle p (fun xs => PMF.pure (replies B.time false xs))) x []).map Prod.fst =
    (B.runWith (PrefixFreePRF.pfOracle p (fun xs => PMF.pure (replies B.time true xs))) x []).map Prod.fst := by
  rw [pf_observation,pf_observation]
  simp only [agree]

end Foundations.NMAC.PairPrefix
