import Definitions.Def_Foundations_SigmaParallel

open SigabaNeo Foundations Cslib Foundations.SigmaParallel
open scoped ENNReal

/-- A single polynomial in the four interface widths and both input machine costs bounds the compiled parallel machine. -/
theorem Foundations.SigmaParallel.parallel_uniform : ∃ K d : ℕ, ∀ i : Args, (parallel i.u i.v i.r i.s i.M i.N).M.cost ≤ K*(size i+1)^d := by
  sorry
