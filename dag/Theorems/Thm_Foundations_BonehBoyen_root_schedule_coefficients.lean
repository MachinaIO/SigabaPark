import Definitions.Def_Foundations_BonehBoyenExceptionalSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalSchedule
open Cslib
open scoped ENNReal
variable {F : Type} [Field F] [DecidableEq F]

theorem Foundations.BonehBoyen.root_schedule_coefficients (us : List F) (x : F) : evalPoly x (coefficients us)=value us x := by sorry
