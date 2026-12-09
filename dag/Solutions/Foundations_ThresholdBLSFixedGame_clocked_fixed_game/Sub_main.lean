import Definitions.Def_Foundations_ThresholdBLSFixedGame

open Foundations
open Foundations.ThresholdBLSFixedGame
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSEmbedding (offset slope)
open Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable {N d : ℕ} (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
variable (J : Finset (Fin N)) (state : W) (A : Machine 2)

theorem solution (denied : ¬ThresholdSpanSharing.accepts mat J) (t Q : ℕ) :
    ThresholdBLSCoins.survival t ^ d * prob (game P code mat (fun ss => encodeTuple (List.ofFn ss))
      J (client P J state A) Q) (BLSMarking.eligible Q) ≤
    prob (BLSForgery.experiment P code Q (machine P mat J state A t)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSFixedGame.bound <;> assumption
