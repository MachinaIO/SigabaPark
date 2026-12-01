import Definitions.Def_Foundations_ThresholdSpanWork

open Foundations Foundations.ThresholdSpanWork
open ThresholdSpanEliminate
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

theorem solution (rs : List (Row F n)) :
    (metered rs).2=solve rs ∧ (metered rs).1≤rs.length^2*(4*n+5) :=
  Foundations.ThresholdSpanWork.bounded rs
