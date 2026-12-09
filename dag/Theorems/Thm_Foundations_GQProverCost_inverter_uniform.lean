import Definitions.Def_Foundations_GQProverCost

open SigabaNeo Cslib Foundations
open Foundations.GQProverInverter Foundations.GQProverCost

/-- The cost polynomial accounts for both malicious prover machines and the binary RSA parameters. -/
theorem Foundations.GQProverCost.inverter_uniform : ∃ K d : ℕ, ∀ i : Args, (inverter i.w i.v i.h i.n i.e i.A i.M).cost ≤ K*(size i+1)^d := by
  sorry
