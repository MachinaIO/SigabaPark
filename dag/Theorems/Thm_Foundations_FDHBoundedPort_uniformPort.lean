import Definitions.Def_Foundations_FDHBoundedPort

open Foundations SigabaNeo Cslib ROM FDHBoundedPort

/-- Uniform total cost of a bounded adaptive FDH oracle call. -/
theorem Foundations.FDHBoundedPort.uniformPort : ∃ K d : ℕ,∀ a,(machine a).cost≤K*(FDHCompiledCache.width a+1)^d := by sorry
