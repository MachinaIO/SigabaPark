import Definitions.Def_Foundations_ThresholdSpanReverseStack

open Foundations Foundations.ThresholdSpanReverseStack
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

theorem solution (rs : List (Row F n)) : (forward rs []).map backward=solve rs :=
  Foundations.ThresholdSpanReverseStack.solver rs
