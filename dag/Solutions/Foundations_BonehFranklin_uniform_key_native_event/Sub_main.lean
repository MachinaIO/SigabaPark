import Definitions.Def_Foundations_BonehFranklinUniformEndpoint

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.UniformEndpoint
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open scoped ENNReal

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (H k : ℕ)
    (E : StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (TicketExperiment.keyGame P p C b A H k true) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (native P p C b A k) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) :=
  Foundations.BonehFranklin.UniformEndpoint.event P p C b A H k E legal
