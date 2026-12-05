import Definitions.Def_Foundations_PrimeAccumulator

open Foundations.PrimeAccumulator

theorem Foundations.PrimeAccumulator.correct {X G : Type} [DecidableEq X] [CommGroup G]
    (g : G) (H : X → ℕ) (hp : ∀ z, (H z).Prime) (s : Finset X) (x : X) :
    (x ∈ s → commit g H (s.erase x) ^ H x = commit g H s) ∧
    (x ∉ s → (∃ z ∈ s, H x = H z) ∨
      (nonmember g H s x).1 ^ H x * commit g H s ^ (nonmember g H s x).2 = g) := by
  sorry
