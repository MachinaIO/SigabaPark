import Definitions.Def_Foundations_ThresholdGapRawCold

open Foundations
open Foundations.ThresholdGapRawCold
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer ThresholdGapRawSetup
open ThresholdGapRawPause ThresholdGapRawGame ThresholdGapRawDispatch
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawCold

theorem solution (bit : Bool) (A : Run Bool) (j : ℕ) :
    (splitRun p (GenericThresholdDecC.implementation p b S E) bit A j {}).map Prod.fst =
      (coldPrefix p (GenericThresholdDecC.implementation p b S E) A j).bind (outcome p b S E bit) := by
  apply Foundations.ThresholdGapRawCold.factor (bit:=bit) (A:=A) (j:=j) <;> assumption
