import Definitions.Def_Foundations_SigmaNativeFinalResume
import Definitions.Def_Foundations_SigmaOrClosedProbe
import Definitions.Def_Foundations_OkamotoAdaptiveWitness

/-! Read the pre-impersonation phase of one five-channel source table. Private
prover operations remain the two external calls; begin saves the exact receive
configuration and the unused source bits. An ordinary source transition never
issues an external call. -/
namespace Foundations.SigmaNativeProbeCapture
open SigabaNeo Cslib Turing StopSim SigmaNativeFinalResume
abbrev W := List Bool
abbrev Spec := fun _ : Fin 2 × W => W
noncomputable def scan (A : Machine 5) (x : W) : W →
    MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 5) x → ProbOracleComp Spec (Option (Saved A))
  | [],_ => pure none
  | bit::bits,cfg => match cfg.tapes.state with
    | none => pure none
    | some q => match stepO A.machine cfg q bit with
      | .inl next => scan A x bits next
      | .inr ((o,w),receive) =>
        if o=2 then pure (some ⟨x,receive [],bits⟩)
        else if hp : o.val<2 then ProbOracleComp.query (⟨o.val,hp⟩,w) >>= fun r => scan A x bits (receive r)
        else scan A x bits (receive [])
theorem bound (A : Machine 5) (x b : W) (cfg : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 5) x) :
    (scan A x b cfg).IsQueryBounded b.length := by
  induction b generalizing cfg with
  | nil => exact .pure ..
  | cons bit bits ih =>
    rw [scan]
    split
    · exact .pure ..
    · split
      · exact (ih _).mono (Nat.le_succ _)
      · split
        · exact .pure ..
        · split
          · apply OracleComp.IsCostBounded.liftBind
            intro r;exact ih _
          · exact (ih _).mono (Nat.le_succ _)
noncomputable def view (A : Machine 5) (x bits : W) (O : Fin 2 × W → StateT (List (Option W)) PMF W) :=
  (ProbOracleComp.runWith O (scan A x bits (A.machine.initialConfig x)) []).map Prod.fst
noncomputable def sampled (A : Machine 5) (x : W) (O : Fin 2 × W → StateT (List (Option W)) PMF W) :=
  (uniformWord A.time).bind fun bits => view A x bits O

theorem hidden {R : SigmaProtocol.Relation} (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (h : SigmaProtocol.SpecialHVZK R p I) (A : Machine 5) (input : W) (y : R.Y) (l r : R.X)
    (hl : R.rel l y) (hr : R.rel r y) :
    sampled A input (SigmaProtocol.wiOracle R p I l y)=sampled A input (SigmaProtocol.wiOracle R p I r y) := by
  unfold sampled
  apply congrArg (PMF.bind _)
  funext bits
  exact SigmaConcurrent.run_eq p I l y h r hl hr (scan A input bits (A.machine.initialConfig input)) [] (by simp)
open Okamoto OkamotoAdaptiveNonce DLog
theorem nonce (P : ZpParams) (v : P.Valid) (h : F P) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (t : ℕ) (laws : ProtocolLaws P v h p t I) (A : Machine 5) (input : W) (x : F P × F P) (y : F P) :
    Probability.CloseTo (sampled A input (SigmaProtocol.wiOracle (rel P v h) p I x y))
      (sampled A input (ideal P v h p I x y)) (A.time*(error P.q t+error P.q t)) := by
  apply Probability.CloseTo.bind_right
  intro b hb
  have len := BitString.length_of_mem_support_uniformList hb
  unfold view
  apply Probability.CloseTo.map
  rw [←len]
  apply (bound A input b _).closeTo_runWith
  intro q s
  cases q with
  | inl n => intro E;simp
  | inr q => simpa using OkamotoAdaptiveNonce.step P v h p I x y t laws q s
end Foundations.SigmaNativeProbeCapture
