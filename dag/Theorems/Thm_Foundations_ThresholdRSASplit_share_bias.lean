import Definitions.Def_Foundations_Impl_ThresholdRSASplit

open Foundations.ThresholdRSASplit

theorem Foundations.ThresholdRSASplit.share_bias (n d : ℕ) (hn : 0 < n) (test : ℤ → ℝ)
    (h : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |testShare n d test - testShare n 0 test| ≤ (d:ℝ) / n^2 := by
  sorry
