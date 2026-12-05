import Definitions.Def_Foundations_GQSigmaCost

open Foundations Foundations.GQSigmaCost Foundations.GQSigmaTape

/-- Uniform cost of all five RSA Sigma tape entries. -/
theorem Foundations.GQSigmaCost.native_uniform : ∃ C d : ℕ,∀ i : A,
    SigmaProtocol.cost (implementation i.P i.k i.h i.n i.e i.s)≤C*(sz i+1)^d := by
  sorry
