import Definitions.Def_Foundations_BonehFranklinGuessClock

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.GuessClock
open SigabaNeo Cslib ROM

theorem Foundations.BonehFranklin.rom_guess_event_probability (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : Guessing.Trace → Prop) (legal : ∀ t, E t → ∃ i, Guessing.selected b t=some i) :
    prob (Guessing.game A.time b (privacyExp g p C b A)) (fun o => ∃ t, o=some t ∧ E t) =
      prob (privacyExp g p C b A) E / (A.time+1 : ℕ) := by sorry
