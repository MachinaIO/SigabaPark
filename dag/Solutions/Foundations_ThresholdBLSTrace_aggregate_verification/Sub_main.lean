import Definitions.Def_Foundations_ThresholdBLSTrace

open Foundations
open Foundations.ThresholdBLSTrace
open Pairing ThresholdBLSLinear ThresholdBLSAccountable ThresholdBLSSpan
variable (P : Certified.Params) {I : Type} [Fintype I] [DecidableEq I]

theorem solution (a : I → F P) (J : Finset I) (h : F P) (ss : I → W) (z : Finset I × W)
    (hz : assemble P (fun i => P.val.g2 (a i).val) J h ss=.inr z) :
    trace z=J ∧ accepts P (fun i => BLSAggregateROM.key P (scalar P (a i))) h J.card z.1 z.2 := by
  apply Foundations.ThresholdBLSTrace.verifies <;> assumption
