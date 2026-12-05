import Definitions.Def_Foundations_BonehBoyenExceptionalSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ExceptionalSchedule
open Cslib
open scoped ENNReal
variable {F : Type} [Field F] [DecidableEq F]

theorem solution [Fintype F] (us : List F) :
    (Probability.PMF.uniformOfFintype F).toOuterMeasure {a | evalPoly a (coefficients us)=0}
      ≤ us.length * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  apply Foundations.BonehBoyen.ExceptionalSchedule.exceptional <;> assumption
