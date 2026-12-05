import Definitions.Def_Foundations_ThresholdVESSProverCost

open Foundations Foundations.ThresholdVESSEndpointCost ShamirRoot

/-- One polynomial uniformly bounds the full bounded-precision dealer prover, including the witness construction, random oracle and oversized-request branch. -/
theorem Foundations.ThresholdVESSProverCost.noninteractive_prover_uniform : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalProver.machine i.P i.k i.d i.w i.b i.t i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c*(size i+1)^k := by
  sorry
