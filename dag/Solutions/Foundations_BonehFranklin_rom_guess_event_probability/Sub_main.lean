import Definitions.Def_Foundations_BonehFranklinGuessClock

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.GuessClock
open SigabaNeo Cslib ROM

theorem solution (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : Guessing.Trace → Prop) (legal : ∀ t, E t → ∃ i, Guessing.selected b t=some i) :
    prob (Guessing.game A.time b (privacyExp g p C b A)) (fun o => ∃ t, o=some t ∧ E t) =
      prob (privacyExp g p C b A) E / (A.time+1 : ℕ) := by
  apply Foundations.BonehFranklin.GuessClock.event <;> assumption
