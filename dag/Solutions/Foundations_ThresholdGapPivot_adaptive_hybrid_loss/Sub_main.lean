import Definitions.Def_Foundations_ThresholdGapPivot

open Foundations
open Foundations.ThresholdGapPivot
open SigabaNeo Cslib ThresholdGapGames Threshold
variable (scope : Word → Word → Word)
open Foundations.ThresholdGapPivot

theorem solution (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (scopedOracle scope p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (scopedOracle scope p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |value p A (pivot scope p f j false)-value p A (pivot scope p f j true)| := by
  apply Foundations.ThresholdGapPivot.loss (p:=p) (f:=f) (A:=A) <;> assumption
