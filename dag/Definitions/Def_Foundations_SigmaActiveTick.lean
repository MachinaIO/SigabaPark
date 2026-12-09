import Definitions.Def_Foundations_SigmaNativeProbeCapture
import Definitions.Def_Foundations_SigmaOrPassEvent

/-! # The five-channel game on a fixed private coin tape
The same evaluator runs before and after the transition to impersonation.
It reads the original transition table, including query continuations. -/
namespace Foundations.SigmaActiveTick
open SigabaNeo Cslib Turing StopSim
abbrev W := List Bool
abbrev Q := Fin 5 × W
abbrev Cfg (A : Machine 5) (x : W) := MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 5) x
noncomputable def eval {S Y : Type} (A : Machine 5) (x : W) (o : Q → StateT S PMF W)
    (endAt : S → Y) : W → Cfg A x → S → PMF Y
  | [],_,s => PMF.pure (endAt s)
  | b::bs,cfg,s => match cfg.tapes.state with
    | none => PMF.pure (endAt s)
    | some q => match stepO A.machine cfg q b with
      | .inl c => eval A x o endAt bs c s
      | .inr (query,recv) => (o query s).bind fun v => eval A x o endAt bs (recv v.1) v.2

abbrev Spec := fun _ : Q => W
def raw (i : Fin 5) (w : W) : ProbOracleComp Spec W := ProbOracleComp.query (i,w)

private theorem tick (A : Machine 5) (x : W) (cfg : Cfg A x) (q : Fin A.states)
    (h : cfg.tapes.state=some q) (b : Bool) :
    A.machine.runConfigFrom (pure b) raw 1 cfg =
      match stepO A.machine cfg q b with
      | .inl c => pure c
      | .inr (v,recv) => (raw v.1 v.2 >>= fun r => pure (recv r)) := by
  simp only [MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,h,map_pure,pure_bind,stepO]
  cases A.machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b <;> rfl

theorem fixed {S Y : Type} (A : Machine 5) (x : W) (o : Q → StateT S PMF W) (endAt : S → Y)
    (bits : W) (cfg : Cfg A x) (s : S) :
    (ProbOracleComp.runWith o (A.machine.runConfigFromCoins raw bits cfg) s).map
      (fun v => endAt v.2)=eval A x o endAt bits cfg s := by
  induction bits generalizing cfg s with
  | nil => simp [eval,ProbOracleComp.runWith_pure]
  | cons b bs ih =>
    cases h : cfg.tapes.state with
    | none => simp [MultiTapePTM.runConfigFromCoins_halted _ _ _ _ h,ProbOracleComp.runWith_pure,eval,h]
    | some q =>
      rw [MultiTapePTM.runConfigFromCoins_cons,tick A x cfg q h b]
      simp only [eval,h]
      cases e : stepO A.machine cfg q b with
      | inl c => simpa only [pure_bind] using ih c s
      | inr a =>
        obtain ⟨⟨i,w⟩,recv⟩ := a
        simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_bind,raw,ProbOracleComp.runWith_query,PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun v => ih (recv v.1) v.2)

theorem sampled {S Y : Type} (A : Machine 5) (x : W) (o : Q → StateT S PMF W) (endAt : S → Y) (s : S) :
    (A.runWith o x s).map (fun v => endAt v.2)=(uniformWord A.time).bind
      fun bits => eval A x o endAt bits (A.machine.initialConfig x) s := by
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  let coin : ProbOracleComp Spec Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  have hc (u : S) : (OracleComp.interpret handle coin).run u=(Probability.PMF.uniformOfFintype Bool).map (fun b => (b,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  have eq := A.machine.run_interpret_runConfigFrom_eq_coins coin raw handle hc A.time (A.machine.initialConfig x) s
  change (ProbOracleComp.runWith o (_ <$> A.machine.runConfigFrom coin raw A.time (A.machine.initialConfig x)) s).map _=_
  rw [ProbOracleComp.runWith_map,PMF.map_comp]
  change (PMF.map (fun z => endAt z.2) ((OracleComp.interpret handle _).run s))=_
  rw [eq,PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun bits => fixed A x o endAt bits _ s)
end Foundations.SigmaActiveTick
