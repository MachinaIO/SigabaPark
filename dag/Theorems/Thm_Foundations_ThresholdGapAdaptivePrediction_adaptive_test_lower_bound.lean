import Definitions.Def_Foundations_ThresholdGapAdaptivePrediction

open Foundations Foundations.ThresholdGapAdaptivePrediction
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

/-- Any randomized adaptive strategy that tests exact equality with the secret coalition and succeeds with probability p on every full-threshold roster requires at least p times the number of proper coalitions in worst-case queries. -/
theorem Foundations.ThresholdGapAdaptivePrediction.adaptive_test_lower_bound {n : ℕ} [NeZero n] (Q : ℕ) (alg : PMF (Policy n Q)) (p : ℝ≥0∞)
    (guarantee : ∀ r, p≤game r alg true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q := by
  sorry
