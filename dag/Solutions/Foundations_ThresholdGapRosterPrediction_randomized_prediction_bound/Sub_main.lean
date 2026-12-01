import Definitions.Def_Foundations_ThresholdGapRosterPrediction

open Foundations Foundations.ThresholdGapRosterPrediction
open Cslib.Probability.PMF
open scoped ENNReal

theorem solution {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n))) (size : ∀ s∈predict.support,s.card≤Q) :
    trial predict true ≤ Q*((2^n-1:ℕ):ℝ≥0∞)⁻¹ :=
  Foundations.ThresholdGapRosterPrediction.lower Q predict size
