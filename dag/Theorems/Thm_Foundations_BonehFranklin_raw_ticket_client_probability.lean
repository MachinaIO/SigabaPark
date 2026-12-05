import Definitions.Def_Foundations_BonehFranklinTicketExperiment

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.TicketExperiment
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open BonehBoyen.DBDHWrapper (fields)

theorem Foundations.BonehFranklin.raw_ticket_client_probability (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (game P p C b A false) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) := by sorry
