import Definitions.Def_Foundations_BonehBoyenExceptionalSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalSchedule
open Cslib
open scoped ENNReal
variable {F : Type} [Field F] [DecidableEq F]

theorem solution (us : List F) (x : F) : evalPoly x (coefficients us)=value us x := by
  apply Foundations.BonehBoyen.ExceptionalSchedule.eval_roots <;> assumption
