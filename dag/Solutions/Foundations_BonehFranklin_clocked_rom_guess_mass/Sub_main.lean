import Definitions.Def_Foundations_BonehFranklinGuessClock

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.GuessClock
open SigabaNeo Cslib ROM

theorem solution (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (t : Guessing.Trace) (i : Word) (h : Guessing.selected b t=some i) :
    Guessing.game A.time b (privacyExp g p C b A) (some t) =
      privacyExp g p C b A t * ((A.time+1 : ℕ) : ENNReal)⁻¹ := by
  apply Foundations.BonehFranklin.GuessClock.guessing <;> assumption
