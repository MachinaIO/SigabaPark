import Definitions.Def_Foundations_ThresholdVESSVerifierCost

open Foundations Foundations.ThresholdVESSEndpointCost ShamirRoot

theorem solution : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalVerifier.machine i.P i.k i.d i.w i.b i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c * (size i + 1)^k :=
  ThresholdVESSEndpointCost.verifier_uniform
