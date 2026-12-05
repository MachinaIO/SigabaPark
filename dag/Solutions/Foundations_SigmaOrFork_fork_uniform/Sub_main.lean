import Definitions.Def_Foundations_SigmaOrFork

open Foundations Foundations.SigmaSharesCost Foundations.SigmaOrFork

/-- A single polynomial bounds the OR extractor dispatcher for arbitrary component machines. -/
theorem solution : ∃ K d : ℕ, ∀ i : Inputs,
    (fork i.u i.v i.h i.M i.N).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  exact Foundations.SigmaOrFork.uniform
