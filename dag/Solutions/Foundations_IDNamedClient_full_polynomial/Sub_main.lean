import Definitions.Def_Foundations_IDNamedClient

open SigabaNeo Foundations Foundations.IDNamedClient

/-- Uniform cost of the native named four-channel reduction -/
theorem solution : ∃ K d : ℕ,∀ i : IDNormalizedCost.Job,(machine i.k i.A i.vk i.ts).cost≤K*(IDNormalizedCost.size i+1)^d := by
  exact uniform
