import Definitions.Def_Foundations_ThresholdBLSGroupedClosed

namespace Foundations.ThresholdBLSGroupedClosed
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource MerkleBounds Probability.PMF

theorem _root_.solution : ∃ C e : ℕ,∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    (reduced i).cost≤C*(size i+1)^e ∧ ThresholdBLSCoins.survival i.rounds ^ i.span.cols *
      prob (ThresholdBLSGroupedSource.experiment i.span.P code i.span.counts i.span.mat i.adv
        (ThresholdBLSGroupedTrial.limits i.span) i.span.rows i.input Q) (BLSMarking.eligible Q) ≤
      prob (BLSForgery.experiment i.span.P code Q (reduced i)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSGroupedClosed.endpoint <;> assumption
end Foundations.ThresholdBLSGroupedClosed
