import Definitions.Def_Foundations_ThresholdBLSShamirTransfer

namespace Foundations.ThresholdBLSShamirTransfer
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirShape Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (A : Adversary) (cap : Limits) (x : W) (t Q : ℕ)

theorem _root_.solution : ThresholdBLSCoins.survival t ^ cap.dimension * prob (ThresholdBLSShamirSource.experiment P code A cap x Q)
    (BLSMarking.eligible Q) ≤ prob (BLSForgery.experiment P code Q (reducer P A cap x t)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSShamirTransfer.game <;> assumption
end Foundations.ThresholdBLSShamirTransfer
