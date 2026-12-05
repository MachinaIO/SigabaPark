import Definitions.Def_Foundations_ThresholdSpanReverseStack

open Foundations Foundations.ThresholdSpanReverseStack
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

/-- Forward elimination followed by reverse pivot substitution returns exactly the recursive solver result, including inconsistent systems. -/
theorem Foundations.ThresholdSpanReverseStack.reverse_stack_solver (rs : List (Row F n)) : (forward rs []).map backward=solve rs := by
  sorry
