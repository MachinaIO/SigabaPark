import Definitions.Def_Foundations_ThresholdBLSAccountEndpoint

open Foundations
open Foundations.ThresholdBLSAccountEndpoint
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity Probability.PMF
open ThresholdBLSAccountChoices ThresholdBLSDynamicStage ThresholdBLSAccountLaunch
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable (A : Adversary) (cap : Limits) (input : W) (t Q : ℕ)

theorem solution : ThresholdBLSCoins.survival t ^ cap.roster *
    prob (ThresholdBLSAccountSource.experiment P code A cap input Q) (·=true) ≤
    prob (BLSForgery.experiment P code Q (reduction P A cap input t)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSAccountEndpoint.bound <;> assumption
