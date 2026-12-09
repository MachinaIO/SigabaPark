import Definitions.Def_Foundations_ThresholdGapAdaptivePrediction

open Foundations Foundations.ThresholdGapAdaptivePrediction
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

theorem solution {n : ℕ} [NeZero n] (Q : ℕ) (alg : PMF (Policy n Q)) (p : ℝ≥0∞)
    (guarantee : ∀ r, p≤game r alg true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q :=
  Foundations.ThresholdGapAdaptivePrediction.lower Q alg p guarantee
