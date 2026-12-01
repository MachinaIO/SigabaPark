import Definitions.Def_Foundations_IDNamedClient
/-! # Honest transcript and challenge coupling for the whole original client
An arbitrary stateful challenger may be used with the free chronological
client. With fresh independent challenges and honest presampled transcripts,
projecting the final registers gives the original native identification game. -/
namespace Foundations.IDOriginalTranscript
open SigabaNeo Cslib Turing IDHostCircuit IDNormalizedPorts IDSessionKernel
abbrev Raw := IDSingleChallenge.Raw
private theorem coins {σ : Type} (A : Machine 4) (o : Fin 4 × W → StateT σ PMF W) (x : W) (s : σ) :
    A.runWith o x s=(uniformWord A.time).bind fun b =>
      ProbOracleComp.runWith o (A.machine.runCoins (fun op w => ProbOracleComp.query (op,w)) b x) s := by
  let raw (op : Fin 4) (w : W) : ProbOracleComp Raw W := ProbOracleComp.query (op,w)
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  let coin : ProbOracleComp Raw Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  have hc (u : σ) : (OracleComp.interpret handle coin).run u=(Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  have eq := A.machine.run_interpret_runConfigFrom_eq_coins coin raw handle hc A.time (A.machine.initialConfig x) s
  change ProbOracleComp.runWith o (_ <$> A.machine.runConfigFrom coin raw A.time (A.machine.initialConfig x)) s=_
  rw [ProbOracleComp.runWith_map]
  change (PMF.map _ ((OracleComp.interpret handle _).run s))=_
  rw [eq,PMF.map_bind]
  apply congrArg (PMF.bind (uniformWord A.time));funext bits
  exact (ProbOracleComp.runWith_map o _ _ s).symm
private theorem pureRun {σ X : Type} (o : Fin 4 × W → StateT σ PMF W) (u : OracleComp Raw X) (s : σ) :
    ProbOracleComp.runWith o (OracleComp.interpret (fun q : Fin 4 × W => ProbOracleComp.query (spec:=Raw) q) u) s=
      (OracleComp.interpret o u).run s := by
  induction u using OracleComp.induction generalizing s with
  | pure a => simp [OracleComp.interpret_pure,ProbOracleComp.runWith_pure]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
    exact congrArg _ (funext fun a => ih a.1 a.2)
theorem live {r h : ℕ} {τ : Type} (A : Machine 4) (g : W → W → W → Prop) (o : O τ h) (x : W) (ts : List W) (t : τ) :
    A.runWith (joint o g) x (IDSessionResume.initial r h ts,t)=(uniformWord A.time).bind fun b =>
      ((OracleComp.interpret (m:=StateT _ PMF) o (IDSessionRun.client (r:=r) A x b ts g)).run t).map (fun a => (a.1.1,a.1.2,a.2)) := by
  rw [coins]
  apply congrArg (PMF.bind _);funext b
  have hr := pureRun (joint (r:=r) o g) (A.machine.runCoins IDSingleChallenge.ask b x) (IDSessionResume.initial r h ts,t)
  simp only [MultiTapePTM.interpret_runCoins,IDSingleChallenge.ask,OracleComp.interpret_query] at hr
  exact hr.trans (IDSessionKernel.full o g _ _ _)
noncomputable def fresh (h : ℕ) : O Unit h := fun w _ => (IDSingleChallenge.fresh h w).map fun c => (c,())
private theorem erase {h : ℕ} {X : Type} (u : OracleComp (IDSingleChallenge.Challenges h) X) :
    ((OracleComp.interpret (m:=StateT Unit PMF) (fresh h) u).run ())=(OracleComp.interpret (IDSingleChallenge.fresh h) u).map fun a => (a,()) := by
  induction u using OracleComp.induction with
  | pure a => simp only [OracleComp.interpret_pure,Probability.PMF.monad_pure_eq_pure,PMF.pure_map];rfl
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind,
      fresh,PMF.bind_map,PMF.map_bind]
    change (((IDSingleChallenge.fresh h q).map (fun c => (c,()))).bind _)=_
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _);funext c;exact ih c
theorem real {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws p I h vk keep g) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (A.runWith (joint (fresh h) g) x (IDSessionResume.initial r h ts,())).map
          (fun a => (a.1,IDNormalHost.project keep a.2.1.1.1))) := by
  rw [IDResumedGame.real p I vk sk keep g law A x]
  apply congrArg (PMF.bind _);funext ts
  rw [live,PMF.map_bind]
  apply congrArg (PMF.bind _);funext b
  rw [erase,PMF.map_comp,PMF.map_comp];rfl
end Foundations.IDOriginalTranscript
