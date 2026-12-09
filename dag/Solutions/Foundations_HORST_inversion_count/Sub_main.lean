import Definitions.Def_Foundations_HORSInversion

open Foundations Foundations.HORST 
variable {I M X Y : Type} [LinearOrder I] [DecidableEq M] [DecidableEq Y]
variable (P : M → Finset I) (f : X → Y) (A : OneQuery P X Y)

theorem solution [Fintype I] [Fintype X] :
    (∑ j : I, ∑ z : X × (I → X),
      if RevealInversion.wins f (f z.1) (inverter P f A (f z.1) z.2 j) then 1 else 0) =
    ∑ z : X × (I → X), if (winningIndex P f A z.2).isSome then (1 : ℕ) else 0 := by
  exact Foundations.HORST.count P f A
