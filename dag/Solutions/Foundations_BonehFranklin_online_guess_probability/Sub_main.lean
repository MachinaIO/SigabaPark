import Definitions.Def_Foundations_BonehFranklinNativeGuess

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.NativeGuess
open SigabaNeo Cslib IndexedSimulator StoppedEvent
open ROM (Word)
open scoped ENNReal

theorem solution (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : Summary → Prop) (legal : ∀ t, E t → ∃ i, selected b t=some i) :
    prob (game P p C b A) (fun z => z.2.stopped=false ∧ E (view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (nativeView t)) / (A.time+1 : ℕ) :=
  Foundations.BonehFranklin.NativeGuess.event P p C b A E legal
