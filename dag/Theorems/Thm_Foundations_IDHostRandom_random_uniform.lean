import Definitions.Def_Foundations_IDHostRandom

open Foundations.IDHostRandom

/-- A randomized closed scheduler invoking the extractor on the common public input. -/
theorem Foundations.IDHostRandom.random_uniform : ∃ K d : ℕ,∀ i : Arg,(machine i).cost≤K*(size i+1)^d := by
  sorry
