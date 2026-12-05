import Definitions.Def_Foundations_ThresholdBLSAccountClosed

open Foundations Foundations.ThresholdBLSAccountClosed
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource ThresholdBLSBudgetRules
open ThresholdBLSRowTape ThresholdBLSAccountChoices Probability.PMF

theorem Foundations.ThresholdBLSAccountClosed.two_stage_width_security : ∃ c e : ℕ, ∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M]
    (code : M ↪ W) (Q : ℕ), (reduced i).cost ≤ c*(ThresholdBLSAccountClosed.size i+1)^e ∧
    ThresholdBLSCoins.survival i.rounds ^ i.cap.roster *
      prob (ThresholdBLSAccountSource.experiment i.p code i.adv i.cap i.input Q) (·=true) ≤
      prob (BLSForgery.experiment i.p code Q (reduced i)) (BLSMarking.eligible Q) := by
  sorry
