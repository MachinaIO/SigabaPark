import Definitions.Def_Foundations_IDDirectGeneratedPrice

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit IDDirectGeneratedFork
open IDBudgetPoly
open Foundations.IDDirectGeneratedPrice

/-- The cost uses the original three-channel attacker and the honest protocol algorithms. -/
theorem solution : ∃ K d : ℕ,∀ i : Instance,(machine i).cost≤K*(size i+1)^d := by
  exact uniform
