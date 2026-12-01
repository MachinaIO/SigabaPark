import Definitions.Def_Foundations_ThresholdGapAdaptivePrediction

open Foundations Foundations.ThresholdGapAdaptivePrediction
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal

theorem solution (C e : ℕ) : ∃ n,∀ alg : PMF (Policy n (C*(n+1)^e)),
    ∃ roster,game roster alg true<1/2 :=
  Foundations.ThresholdGapAdaptivePrediction.no_polynomial C e
