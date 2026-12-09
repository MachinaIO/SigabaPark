import Definitions.Def_Foundations_ThresholdBLSRosterView

open Foundations
open Foundations.ThresholdBLSRosterView
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSSource ThresholdBLSRosterRuntime
open ThresholdBLSTwistPorts (pointSize point_len)
variable (P : Certified.Params) {N : ℕ} (c : Choice) (v : Fin c.n) (hn : c.n≤N)

theorem solution (a : F P) (r : Fin N → F P) (size : c.bits.length=c.n) (pick : ThresholdBLSAccountSource.victim c=some v) :
    record P N c (P.val.g2 a.val) r=ThresholdBLSAccountWin.record P (keys P c v hn a r) v
      (ThresholdBLSAccountSource.view P c (fun i => P.val.g2 (keys P c v hn a r i).val)
        (ThresholdBLSFraming.leak P v (keys P c v hn a r))) := by
  apply Foundations.ThresholdBLSRosterView.record_eq <;> assumption
