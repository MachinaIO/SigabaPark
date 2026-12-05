import Definitions.Def_Foundations_RevealInversion

open Foundations Foundations.RevealInversion 
variable {I X Y : Type} [DecidableEq I] [DecidableEq Y] [Fintype I] [Fintype X]

theorem solution {R : Type} [Fintype R] [Nonempty R] [Nonempty I] [Nonempty X]
    (f : X → Y) (A : R → Strategy I X Y) (t : ℕ) :
    let good := ∑ r : R, ∑ xs : I → X, if (real f (A r) t xs).isSome then (1 : ℕ) else 0
    let inv := ∑ r : R, ∑ j : I, ∑ z : X × (I → X),
      if wins f (f z.1) (reduce f (A r) t (f z.1) z.2 j) then (1 : ℕ) else 0
    (good : ℚ) / (Fintype.card R * Fintype.card (I → X)) =
      Fintype.card I * ((inv : ℚ) /
        (Fintype.card R * Fintype.card I * Fintype.card X * Fintype.card (I → X))) := by
  exact Foundations.RevealInversion.advantage f A t
