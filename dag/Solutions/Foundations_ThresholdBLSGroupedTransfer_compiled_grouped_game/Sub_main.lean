import Definitions.Def_Foundations_ThresholdBLSGroupedTransfer

namespace Foundations.ThresholdBLSGroupedTransfer
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSSelection ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Probability.PMF
variable (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (A : Adversary) (x : W) (t Q : ℕ)

theorem _root_.solution : ThresholdBLSCoins.survival t ^ i.cols *
    prob (ThresholdBLSGroupedSource.experiment i.P code i.counts i.mat A (ThresholdBLSGroupedTrial.limits i) i.rows x Q) (BLSMarking.eligible Q) ≤
    prob (BLSForgery.experiment i.P code Q (reducer i A x t)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSGroupedTransfer.game <;> assumption
end Foundations.ThresholdBLSGroupedTransfer
