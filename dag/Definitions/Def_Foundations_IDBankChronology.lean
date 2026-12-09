import Definitions.Def_Foundations_IDPublicNomination
import Definitions.Def_Foundations_IDSampledSecurity
import Definitions.Def_Foundations_IDFullFork
/-! # Matching the named challenger to the original commitment chronology
In a replay the forwarded commitments appear in the same order in both logs.
Each log entry carries the challenge actually returned at that position. -/
namespace Foundations.IDBankChronology
open SigabaNeo Cslib IDNamedFork IDSessionKernel
def tag {h : ℕ} (cs : List (C h)) : List W → List (W × C h)
  | [] => []
  | w::ws => (w,cs.headD (fun _ => false))::tag cs.tail ws
noncomputable def queue (h : ℕ) : O (IDNativeReplay.Bank h) h :=
  fun w s => PMF.pure (s.1.headD (fun _ => false),s.1.tail,s.2++[w])
theorem external (h : ℕ) : encoded (queue h)=IDNativeReplay.bank := by
  funext q s;simp [encoded,queue,IDNativeReplay.bank]
private theorem trace {h : ℕ} {X : Type} (u : OracleComp (IDSingleChallenge.Challenges h) X)
    (l : List (W × C h)) (cs : List (C h)) (log : List W) :
    let a := OracleComp.runWithAnswers (fun _ => false) u cs
    ((OracleComp.interpret (m:=StateT _ PMF) (queue h)
        ((OracleComp.interpret (m:=StateT _ (OracleComp _)) IDSessionResume.record u).run l)).run (cs,log))=
      PMF.pure ((a.1,l++tag cs a.2),cs.drop a.2.length,log++a.2) := by
  induction u using OracleComp.induction generalizing cs l log with
  | pure a => simp [OracleComp.interpret_pure,OracleComp.runWithAnswers,OracleComp.runWithAnswersState,tag]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,IDSessionResume.record,OracleComp.interpret_map,
      StateT.run_bind,StateT.run_map,Probability.PMF.monad_bind_eq_bind,ProbOracleComp.runWith_bind,
      OracleComp.runWithAnswers_query_bind]
    try simp only [map_bind,Function.comp_apply,OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,
      queue,Probability.PMF.monad_bind_eq_bind,PMF.pure_bind]
    try dsimp only
    rw [show StateT.run (IDSessionResume.record (h:=h) q) l =
      (fun c : C h => (c,l++[(q,c)])) <$> (OracleComp.query q : OracleComp (IDSingleChallenge.Challenges h) (C h)) from rfl]
    simp only [OracleComp.interpret_map,OracleComp.interpret_query,StateT.run_map,queue,
      PMF.pure_map,PMF.pure_bind]
    rw [show StateT.run (queue h q) (cs,log)=PMF.pure (cs.headD (fun _ => false),cs.tail,log++[q]) from rfl]
    simp only [PMF.pure_map,PMF.pure_bind,Functor.map,Function.comp_apply]
    rw [ih]
    simp [tag,List.drop_tail,List.append_assoc]
theorem recorded {r h : ℕ} (A : Machine 4) (x b : W) (ts : List W) (g : W → W → W → Prop) (cs : List (C h)) :
    let a := OracleComp.runWithAnswers (fun _ => false) (IDSingleChallenge.program (r:=r) A x b ts g) cs
    ((OracleComp.interpret (m:=StateT _ PMF) (queue h) (IDSessionRun.client (r:=r) A x b ts g)).run (cs,[]))=
      PMF.pure ((a.1.1,a.1.2,tag cs a.2),cs.drop a.2.length,a.2) := by
  rw [IDSessionRun.run,OracleComp.interpret_map,StateT.run_map]
  rw [trace]
  simp [IDSessionResume.arrange]
end Foundations.IDBankChronology
