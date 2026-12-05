import Definitions.Def_Foundations_IDPrivatePortCost

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort MerkleBounds
open Foundations.IDPrivatePortCost

/-- The budget includes the input capacity, number of verifier slots, parameter word and verifier machine. The polynomial is independent of their values. -/
theorem Foundations.IDPrivatePortCost.continuation_cost (ch : Fin 4) : Poly price (fun v => (post ch v.1 v.2).bound) := by
  sorry
