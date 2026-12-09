import Definitions.Def_Foundations_ThresholdGapRosterWorstCase

open Foundations Foundations.ThresholdGapRosterWorstCase
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

/-- A randomized precommitment attaining probability p on each fixed proper coalition needs at least p times the exact exponential roster count in list capacity. -/
theorem Foundations.ThresholdGapRosterWorstCase.worst_case_prediction_cost {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n)))
    (size : ∀ s∈predict.support,s.card≤Q) (p : ℝ≥0∞) (guarantee : ∀ z, p≤against predict z true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q := by
  sorry
