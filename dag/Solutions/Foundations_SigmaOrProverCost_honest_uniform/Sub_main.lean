import Definitions.Def_Foundations_SigmaOrProverCost

open SigabaNeo Foundations Foundations.SigmaShares Foundations.SigmaORView Foundations.SigmaOrProverCost
open Foundations.SigmaSharesCost

/-- One polynomial bounds both choices of the real branch for the compiled first move and response. -/
theorem solution : ∃ K d : ℕ, ∀ (i : Inputs) (left : Bool),
    (SigmaOrHonest.commit left i.u i.v i.h i.a i.b i.j i.k i.M i.N).M.cost +
    (SigmaOrResponse.respond left i.h i.a i.b i.k i.M).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  exact Foundations.SigmaOrProverCost.uniform
