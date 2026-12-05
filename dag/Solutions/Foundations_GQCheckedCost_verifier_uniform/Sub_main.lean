import Definitions.Def_Foundations_GQCheckedCost

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.GQCheckedCost
open Foundations.GQChecked

/-- Uniform cost of total GQ verification in the binary operand width. -/
theorem solution : ∃ K d : ℕ, ∀ W n e, (validator W n e).cost ≤ K*(W+1)^d := by
  exact Foundations.GQCheckedCost.uniform
