import Definitions.Def_Foundations_ThresholdGapRawPause

open Foundations
open Foundations.ThresholdGapRawPause
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot
variable (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig)
open Foundations.ThresholdGapRawPause

theorem solution (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p I false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p I true) (ThresholdDec.paramsWord p) {})|≤
    ∑ j∈Finset.range A.time, |outputsOne (splitRun p I false (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j {})-
      outputsOne (splitRun p I true (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) j {})| := by
  apply Foundations.ThresholdGapRawPause.reduction (A:=A) <;> assumption
