import Definitions.Def_Foundations_SigmaProverCost

open SigabaNeo Cslib Foundations
open Foundations.SigmaProverFork Foundations.SigmaProverCost

/-- One polynomial bounds both prover invocations and the finishing machine. -/
theorem solution : ∃ K d : ℕ, ∀ i : Args,
    (inverter i.p i.u i.v i.h i.r i.A i.M i.F).cost ≤ K*(size i+1)^d := by
  exact Foundations.SigmaProverCost.uniform
