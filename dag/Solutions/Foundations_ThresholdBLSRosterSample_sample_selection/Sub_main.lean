import Definitions.Def_Foundations_ThresholdBLSRosterSample

open Foundations
open Foundations.ThresholdBLSRosterSample
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSTwistPorts (pointSize point_len)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) (n : ℕ)

theorem solution (t : ℕ) (select : Machine) (input : W) (a : F P) :
    (machine P n t select input).run (P.val.g2 a.val)=(select.run input).bind fun raw =>
      (ThresholdBLSCoins.vector P t).map (fun r => encodeTuple [raw,sample P n (P.val.g2 a.val) r]) := by
  apply Foundations.ThresholdBLSRosterSample.law <;> assumption
