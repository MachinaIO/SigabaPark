import Definitions.Def_Foundations_BonehFranklinStoppedEvent

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.StoppedEvent
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

theorem solution (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool)
    (β : S P) (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (E : Summary → Prop)
    (legal : ∀ t, E t → ∃ i, selected b t=some i) :
    (stopped P p C idx b β u a A).toOuterMeasure {z | z.2.stopped=false ∧ E (view z)} =
      ((NativePorts.trial P p C idx b β u a A).map view).toOuterMeasure {t | selectedAt idx b t ∧ E t} :=
  Foundations.BonehFranklin.StoppedEvent.restricted P p C idx b β u a A E legal
