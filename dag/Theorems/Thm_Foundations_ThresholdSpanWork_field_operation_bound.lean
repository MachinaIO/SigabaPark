import Definitions.Def_Foundations_ThresholdSpanWork

open Foundations Foundations.ThresholdSpanWork
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

/-- The instrumented finite-field solver computes the row-elimination result with at most m squared times (4n+5) field-operation charges for m equations in n unknowns. -/
theorem Foundations.ThresholdSpanWork.field_operation_bound (rs : List (Row F n)) :
    (metered rs).2=solve rs ∧ (metered rs).1≤rs.length^2*(4*n+5) := by
  sorry
