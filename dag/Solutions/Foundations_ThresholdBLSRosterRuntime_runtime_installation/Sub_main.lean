import Definitions.Def_Foundations_ThresholdBLSRosterRuntime

open Foundations
open Foundations.ThresholdBLSRosterRuntime
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSSource
open ThresholdBLSTwistPorts (pointSize point_len)
open SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cascade.PacketChain ShamirRoot
open ThresholdBLSRosterDraw (draw)
variable (P : Certified.Params) (n : ℕ)

theorem solution (t : ℕ) (A : Machine) (input : W) (k : F P) :
    let pk := P.val.g2 k.val
    let B := (ThresholdBLSRosterDraw.machine P n t A input).time
    (machine P n t A input).run pk=(A.run input).bind fun raw =>
      (ThresholdBLSCoins.vector P t).bind fun r => (install P n B).M.run (encodeTuple [raw,draw P n pk r]) := by
  apply Foundations.ThresholdBLSRosterRuntime.game <;> assumption
