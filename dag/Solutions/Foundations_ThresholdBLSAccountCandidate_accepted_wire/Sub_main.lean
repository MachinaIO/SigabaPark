import Definitions.Def_Foundations_ThresholdBLSAccountCandidate

open Foundations
open Foundations.ThresholdBLSAccountCandidate
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
variable {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W) {N : ℕ}

theorem solution (v : Fin N) (raw : W) (hit : v∈(ThresholdBLSAccountSource.output code N raw).2.1) :
    let o := ThresholdBLSAccountSource.output code N raw
    raw=encodeTuple [code o.1,List.ofFn (fun i : Fin N => decide (i∈o.2.1)),o.2.2] := by
  apply Foundations.ThresholdBLSAccountCandidate.wire <;> assumption
