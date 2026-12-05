import Definitions.Def_Foundations_ThresholdGapAdaptiveDH

open Foundations
open Foundations.ThresholdGapAdaptiveDH
open Cslib Cslib.Probability.PMF ThresholdGapSpan ThresholdGapDH ThresholdFeldmanSharing ThresholdElGamalFull
variable {q t : ℕ} [Fact q.Prime] {M G : Type} [Fintype M] [DecidableEq M] [CommGroup G]
open Foundations.ThresholdGapAdaptiveDH

theorem solution (g : G) (hg : g^q=1) (A : AType t M G q) :
    thresholdWin g A true ≤ ordinaryWin g (reduce A) true := by
  apply Foundations.ThresholdGapAdaptiveDH.security (g:=g) (hg:=hg) (A:=A) <;> assumption
