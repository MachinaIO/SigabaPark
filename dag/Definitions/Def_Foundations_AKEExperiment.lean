import Definitions.Def_Foundations_AKEPartner

/-! # Real and effective keys at the protocol boundary in the Chapter 21 attack game
The protocol driver owns registration, user and TTP machines, a network-only log,
and timestamps. Its step updates ordinary state independently of the choice
of experiment. On completion the challenger supplies either the real or effective
key together with the outgoing message and the public partner identity.
-/
namespace Foundations.AKEExperiment
open SigabaNeo Cslib AKEPartner

structure Partner where
  machine : Machine
  deterministic : machine.Deterministic

def classification : W → Class
  | false :: bits => connected (bits.takeWhile id).length
  | [true] => fresh
  | _ => vulnerable

structure Event where
  output : W
  finished : Option Finish := none

structure Driver (S : Type) where
  init : PMF S
  publicInput : S → W
  step : Fin 7 × W → StateT S PMF Event
  publicLog : S → W
  exposure : S → Exposure
  clock : S → ℕ

def encodeResult (out peer : W) (key : Option W) := encodeTuple
  [out,peer,match key with | none => [] | some w => true :: w]

noncomputable def deliver {S : Type} (d : Driver S) (pf : Partner) (K : PMF W) (m : Mode)
    (ideal : Bool) (query : Fin 7 × W) (state : S × List Record) : PMF (W × (S × List Record)) :=
  (d.step query state.1).bind fun r =>
    match r.1.finished with
    | none => PMF.pure (r.1.output,r.2,state.2)
    | some i =>
      if ideal then
        (pf.machine.run (d.publicLog r.2)).bind fun code =>
          let cls := classification code
          (effective K m (d.exposure r.2) state.2 i (d.clock r.2) cls).map fun key =>
            (encodeResult r.1.output i.peer key,r.2,⟨i,cls,key⟩::state.2)
      else PMF.pure (encodeResult r.1.output i.peer (some i.actual),r.2,state.2)

noncomputable def experiment {S : Type} (d : Driver S) (pf : Partner) (K : PMF W)
    (m : Mode) (ideal : Bool) (A : Machine 7) (params : W) :=
  d.init.bind fun s => (A.runWith (deliver d pf K m ideal) (encodeTuple [params,d.publicInput s]) (s,[])).map Prod.fst

noncomputable def advantage {S : Type} (d : Driver S) (pf : Partner) (K : PMF W)
    (m : Mode) (A : Machine 7) (params : W) : ℝ :=
  |prob (experiment d pf K m false A params) (·=[true]) -
    prob (experiment d pf K m true A params) (·=[true])|

theorem real_step {S : Type} (d : Driver S) (pf : Partner) (K : PMF W) (m : Mode)
    (query : Fin 7 × W) (s : S) (rs : List Record) :
    deliver d pf K m false query (s,rs)=(d.step query s).map (fun r =>
      (match r.1.finished with | none => r.1.output | some i => encodeResult r.1.output i.peer (some i.actual),r.2,rs)) := by
  unfold deliver
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  cases h : r.1.finished <;> simp [h,Function.comp_def]

theorem observation {S : Type} (d : Driver S) (pf : Partner) (K : PMF W) (m : Mode)
    (ideal : Bool) (q : Fin 7 × W) (s : S) (rs : List Record) :
    (deliver d pf K m ideal q (s,rs)).map (fun x => x.2.1)=(d.step q s).map Prod.snd := by
  unfold deliver
  rw [PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  cases h : r.1.finished with
  | none => simp [h]
  | some i =>
    cases ideal
    · simp [h]
    · simp only [h,ite_true,PMF.map_bind,PMF.map_comp,Function.comp_def]
      simp only [show ∀ (μ : PMF (Option W)), μ.map (fun _ => r.2)=PMF.pure r.2 from fun μ => PMF.map_const ..,
        PMF.bind_const]

end Foundations.AKEExperiment
