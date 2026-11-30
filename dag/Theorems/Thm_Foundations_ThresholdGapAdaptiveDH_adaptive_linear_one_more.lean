import Definitions.Def_Foundations_ThresholdGapAdaptiveDH

open Foundations
open Foundations.ThresholdGapAdaptiveDH
open Cslib Cslib.Probability.PMF ThresholdGapSpan ThresholdGapDH ThresholdFeldmanSharing ThresholdElGamalFull
variable {q t : ℕ} [Fact q.Prime] {M G : Type} [Fintype M] [DecidableEq M] [CommGroup G]
open Foundations.ThresholdGapAdaptiveDH

theorem Foundations.ThresholdGapAdaptiveDH.adaptive_linear_one_more (g : G) (hg : g^q=1) (A : AType t M G q) :
    thresholdWin g A true ≤ ordinaryWin g (reduce A) true := by
  sorry
