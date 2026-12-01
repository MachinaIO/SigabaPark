import Definitions.Def_Foundations_SchnorrGeneratedCost

open Foundations
open SigabaNeo DLog SigmaProtocol MerkleBounds SchnorrGeneratedViews
open Foundations.SchnorrGeneratedCost

/-- The polynomial is uniform over groups, attacker descriptions and all clocks. It includes building the public key headers, generating every conversation, both executions and the modular extraction routine. -/
theorem Foundations.SchnorrGeneratedCost.discrete_log_cost : ∃ K d : ℕ,∀ v : Job,(SchnorrGeneratedDL.machine v.r v.P v.p v.d v.t v.A).cost≤K*(size v+1)^d := by
  sorry
