import Definitions.Def_Foundations_SigmaSharesCost

open Foundations Foundations.SigmaShares Foundations.SigmaSharesCost Foundations.SigmaORView Foundations.ShamirRoot

/-- The sum of the three compiled costs admits one polynomial over all widths and both branch costs. -/
theorem Foundations.SigmaSharesCost.composition_uniform : ∃ K d : ℕ, ∀ i : Inputs,
    (seq (andStage i.u i.v i.h 3 3 i.M i.N) verdict).M.cost +
    (seq (orStage i.u i.v i.h 3 3 i.M i.N) verdict).M.cost +
    (simulator i.u i.v i.h i.a i.b i.j i.k i.M i.N).M.cost ≤ K*(size i+1)^d := by
  sorry
