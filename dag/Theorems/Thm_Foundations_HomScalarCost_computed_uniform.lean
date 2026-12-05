import Definitions.Def_Foundations_HomScalarCost

open SigabaNeo Cslib Foundations Foundations.HomScalarCost Foundations.HomSigmaTape Foundations.HomScalarExtraction

/-- Uniform compiler cost accounting for group machines and the public order bit width. -/
theorem Foundations.HomScalarCost.computed_uniform : ∃ C d : ℕ,∀ i : Args,
    SigmaProtocol.cost (implementation (kit i.ops i.m) i.header)≤C*(size i+1)^d := by
  sorry
