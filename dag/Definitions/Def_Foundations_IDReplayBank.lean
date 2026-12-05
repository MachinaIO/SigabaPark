import Definitions.Def_Foundations_IDReplayNative
import Definitions.Def_Foundations_IDChallengeBankTape
/-! # Serialized replay against the challenge bank
One fixed source-independent input format serves both forks. The complete native
output law includes the unused bank suffix and the chronological commitment log. -/
namespace Foundations.IDReplayBank
open SigabaNeo Cslib Turing IDNativeReplay IDNamedFork
private theorem logLaw {h : ℕ} {X : Type} (u : OracleComp Spec X) (s : Bank h) :
    let report := OracleComp.runWithAnswers (fun _ => false)
      (OracleComp.interpret (fun q => ask h q.1 q.2) u) s.1
    ProbOracleComp.runWith bank (OracleComp.interpret (fun q => raw q.1 q.2) u) s=
      PMF.pure (report.1,s.1.drop report.2.length,s.2++report.2) := by
  induction u using OracleComp.induction generalizing s with
  | pure x => simp [OracleComp.interpret_pure,ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,raw,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,bank,PMF.pure_bind,ask,map_bind,OracleComp.runWithAnswers_query_bind]
    simp only [raw,ask] at ih
    rw [ih]
    simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply,OracleComp.runWithAnswers_query_bind]
    simp [List.drop_tail,List.append_assoc]

theorem run {r h : ℕ} (A : Machine 1) (N : ℕ) (x b : W) (v : Fin r → C h)
    (len : (IDPairLoader.outer b x).length≤N) :
    ((IDReplayNative.machine A N).runWith bank (IDPairLoader.outer b x) (List.ofFn v,[])).map
      (fun a => (a.1,a.2.2))=PMF.pure (evaluate A x b v) := by
  rw [IDReplayNative.run _ _ _ _ _ _ len]
  have L := logLaw (A.machine.runCoins baseAsk b x) (List.ofFn v,[])
  simp only [MultiTapePTM.interpret_runCoins,baseAsk,OracleComp.interpret_query] at L
  change (ProbOracleComp.runWith bank (A.machine.runCoins raw b x) (List.ofFn v,[])).map _=_
  rw [L,PMF.pure_map];rfl
end Foundations.IDReplayBank
