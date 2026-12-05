import Definitions.Def_Foundations_ThresholdGapRosterPrediction

open Foundations Foundations.ThresholdGapRosterPrediction
open Cslib.Probability.PMF
open scoped ENNReal

/-- Against a fresh uniform proper coalition, any randomized list of at most Q guesses succeeds with probability at most Q divided by the number of proper coalitions. -/
theorem Foundations.ThresholdGapRosterPrediction.randomized_prediction_bound {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n))) (size : ∀ s∈predict.support,s.card≤Q) :
    trial predict true ≤ Q*((2^n-1:ℕ):ℝ≥0∞)⁻¹ := by
  sorry
