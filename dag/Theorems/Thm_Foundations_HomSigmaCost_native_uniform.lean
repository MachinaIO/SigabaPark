import Definitions.Def_Foundations_HomSigmaCost

open Foundations Foundations.HomSigmaCost Foundations.HomSigmaTape

/-- Uniform cost of the five homomorphism entries charging the supplied machines. -/
theorem Foundations.HomSigmaCost.native_uniform : ∃ C d : ℕ,∀ (K : Kit) P,
    SigmaProtocol.cost (implementation K P)≤C*(sz (K,P)+1)^d := by
  sorry
