import Definitions.Def_Foundations_SigmaAndHonest

open Foundations Foundations.SigmaAndHonest

/-- The cost of the compiled AND first move is polynomial in widths and component costs. -/
theorem Foundations.SigmaAndHonest.first_move_uniform : ∃ K d : ℕ, ∀ i : SigmaSharesCost.Inputs,
    (commit i.u i.v i.a i.b i.j i.k i.M i.N).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  sorry
