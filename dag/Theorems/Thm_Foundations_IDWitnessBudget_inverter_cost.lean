import Definitions.Def_Foundations_IDWitnessBudget

open Foundations
open SigabaNeo IDBudgetPoly SigmaProtocol
open Foundations.IDWitnessBudget

/-- Both complete passes, each initialization, and the final Sigma extractor are charged to one polynomial in original machines, widths and parameters. -/
theorem Foundations.IDWitnessBudget.inverter_cost : ∃ K d : ℕ,∀ v : Job,(IDPublicWitness.build v.r v.R v.p v.J v.d v.I v.A v.M).cost≤K*(size v+1)^d := by
  sorry
