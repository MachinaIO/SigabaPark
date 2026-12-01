import Definitions.Def_Foundations_FDHNativeInversionCost

open Foundations SigabaNeo Cslib ROM FDHNativeInversion

/-- Uniform total cost of the compiled TDP inversion reduction. -/
theorem solution : ∃ K d : ℕ,∀ a,(machine a).cost≤K*(width a+1)^d := by
  exact FDHNativeInversion.uniform
