import Definitions.Def_Foundations_ThresholdVESSVerifierCost

open Foundations Foundations.ThresholdVESSEndpointCost ShamirRoot

/-- One polynomial uniformly bounds the full public verifier, including parsing, replay, malformed-proof rejection and the shared oracle. -/
theorem Foundations.ThresholdVESSVerifierCost.noninteractive_verifier_uniform : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalVerifier.machine i.P i.k i.d i.w i.b i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c * (size i + 1)^k := by
  sorry
