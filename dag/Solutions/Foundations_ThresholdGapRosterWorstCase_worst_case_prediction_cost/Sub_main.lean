import Definitions.Def_Foundations_ThresholdGapRosterWorstCase

open Foundations Foundations.ThresholdGapRosterWorstCase
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

theorem solution {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n)))
    (size : ∀ s∈predict.support,s.card≤Q) (p : ℝ≥0∞) (guarantee : ∀ z, p≤against predict z true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q :=
  Foundations.ThresholdGapRosterWorstCase.necessary Q predict size p guarantee
