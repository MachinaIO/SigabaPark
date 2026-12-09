import Definitions.Def_Foundations_ThresholdVESSProverCost

open Foundations Foundations.ThresholdVESSEndpointCost ShamirRoot

theorem solution : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalProver.machine i.P i.k i.d i.w i.b i.t i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c*(size i+1)^k :=
  ThresholdVESSEndpointCost.prover_uniform
