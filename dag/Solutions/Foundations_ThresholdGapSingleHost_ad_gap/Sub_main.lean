import Definitions.Def_Foundations_ThresholdGapSingleHost

open Foundations
open Foundations.ThresholdGapSingleHost
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot
variable (scope : Word → Word → Word)
open Foundations.ThresholdGapSingleHost

theorem solution (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |attack (fun _ d => d) p f A j false-attack (fun _ d => d) p f A j true| := by
  apply Foundations.ThresholdGapSingleHost.adOnly (p:=p) (f:=f) (A:=A) <;> assumption
