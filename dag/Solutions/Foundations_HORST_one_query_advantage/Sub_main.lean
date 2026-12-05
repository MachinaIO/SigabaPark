import Definitions.Def_Foundations_HORSInversion

open Foundations Foundations.HORST 
variable {I M X Y : Type} [LinearOrder I] [DecidableEq M] [DecidableEq Y]
variable (P : M → Finset I) (f : X → Y)

theorem solution [Fintype I] [Fintype X] {R : Type} [Fintype R] [Nonempty R] [Nonempty I] [Nonempty X]
    (drivers : R → OneQuery P X Y) :
    let good := ∑ r : R, ∑ xs : I → X, if (winningIndex P f (drivers r) xs).isSome then (1 : ℕ) else 0
    let inv := ∑ r : R, ∑ j : I, ∑ z : X × (I → X),
      if RevealInversion.wins f (f z.1) (inverter P f (drivers r) (f z.1) z.2 j) then (1 : ℕ) else 0
    (good : ℚ) / (Fintype.card R * Fintype.card (I → X)) =
      Fintype.card I * ((inv : ℚ) /
        (Fintype.card R * Fintype.card I * Fintype.card X * Fintype.card (I → X))) := by
  exact Foundations.HORST.advantage P f drivers
