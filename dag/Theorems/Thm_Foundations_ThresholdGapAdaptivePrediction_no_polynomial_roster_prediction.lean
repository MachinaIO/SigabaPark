import Definitions.Def_Foundations_ThresholdGapAdaptivePrediction

open Foundations Foundations.ThresholdGapAdaptivePrediction
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

/-- For every polynomial exact-roster query budget there is a population for which every randomized adaptive predictor succeeds with probability less than one half on some fixed proper coalition. -/
theorem Foundations.ThresholdGapAdaptivePrediction.no_polynomial_roster_prediction (C e : ℕ) : ∃ n,∀ alg : PMF (Policy n (C*(n+1)^e)),
    ∃ roster,game roster alg true<1/2 := by
  sorry
