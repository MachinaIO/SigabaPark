import Definitions.Def_Foundations_ThresholdBLSShamirClosed

namespace Foundations.ThresholdBLSShamirClosed
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource Probability.PMF
open ThresholdBLSShamirShape ThresholdBLSBudgetRules

theorem _root_.solution : ∃ C e : ℕ,∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    (reduced i).cost≤C*(size i+1)^e ∧ ThresholdBLSCoins.survival i.rounds ^ i.cap.dimension *
      prob (ThresholdBLSShamirSource.experiment i.P code i.adv i.cap i.x Q) (BLSMarking.eligible Q) ≤
      prob (BLSForgery.experiment i.P code Q (reduced i)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSShamirClosed.endpoint <;> assumption
end Foundations.ThresholdBLSShamirClosed
