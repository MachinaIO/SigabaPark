import Definitions.Def_Foundations_BonehFranklinRealGuess

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.RealGuess
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (tw : twistLaw P) (E : StoppedEvent.Summary → Prop)
    (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (real P p C b A) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) :=
  Foundations.BonehFranklin.RealGuess.event P p C b A tw E legal
