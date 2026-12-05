import Definitions.Def_Foundations_BonehFranklinTicketExperiment

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.TicketExperiment
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open BonehBoyen.DBDHWrapper (fields)

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (game P p C b A false) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) :=
  Foundations.BonehFranklin.TicketExperiment.event P p C b A E legal
