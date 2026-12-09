import Definitions.Def_Foundations_IDNamedFork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
/-! # Coupling the named-verifier execution to the native attacker clock
Presampling exactly one private bit per transition preserves the output and the
entire external state, including all commitments and the remaining challenges. -/
namespace Foundations.IDNativeReplay
open SigabaNeo Cslib Cslib.Probability Turing IDNamedFork
abbrev Spec := fun _ : Fin 1 × W => W
def raw (op : Fin 1) (x : W) : ProbOracleComp Spec W := ProbOracleComp.query (op,x)
theorem coins {S : Type} (A : Machine 1) (o : Fin 1 × W → StateT S PMF W) (x : W) (s : S) :
    A.runWith o x s=(uniformWord A.time).bind fun b => ProbOracleComp.runWith o (A.machine.runCoins raw b x) s := by
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  let coin : ProbOracleComp Spec Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  have hc (u : S) : (OracleComp.interpret handle coin).run u=(PMF.uniformOfFintype Bool).map (fun b => (b,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  have eq := A.machine.run_interpret_runConfigFrom_eq_coins coin raw handle hc A.time (A.machine.initialConfig x) s
  change ProbOracleComp.runWith o (_ <$> A.machine.runConfigFrom coin raw A.time (A.machine.initialConfig x)) s=_
  rw [ProbOracleComp.runWith_map]
  change (PMF.map _ ((OracleComp.interpret handle _).run s))=_
  rw [eq,PMF.map_bind]
  apply congrArg (PMF.bind (uniformWord A.time))
  funext bits
  exact (ProbOracleComp.runWith_map o _ _ s).symm
abbrev Bank (h : ℕ) := List (C h) × List W
noncomputable def bank {h : ℕ} (q : Fin 1 × W) (s : Bank h) : PMF (W × Bank h) :=
  PMF.pure (List.ofFn (s.1.headD (fun _ => false)),s.1.tail,s.2++[q.2])
def baseAsk (op : Fin 1) (x : W) : OracleComp Spec W := OracleComp.query (op,x)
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
theorem execution {r h : ℕ} (A : Machine 1) (x : W) (v : Fin r → C h) :
    (A.runWith bank x (List.ofFn v,[])).map (fun a => (a.1,a.2.2))=
      (uniformWord A.time).map (fun b => evaluate A x b v) := by
  rw [coins,PMF.map_bind,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind (uniformWord A.time))
  funext b
  have L := logLaw (A.machine.runCoins baseAsk b x) (List.ofFn v,[])
  simp only [Turing.MultiTapePTM.interpret_runCoins,baseAsk,OracleComp.interpret_query] at L
  rw [L,PMF.pure_map]
  rfl
end Foundations.IDNativeReplay
