import Definitions.Def_Foundations_IDCompiledCost

open SigabaNeo Cslib Foundations Foundations.IDCompiledCost

/-- Uniform description and running-time cost of the closed replay-and-bank machine. -/
theorem Foundations.IDCompiledCost.closed_uniform : ∃ K d : ℕ,∀ x : Arg,(IDCompiledPass.machine x.A x.N x.r x.h).cost≤K*(size x+1)^d := by
  sorry
