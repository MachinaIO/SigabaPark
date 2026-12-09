import Definitions.Def_Foundations_FSElGamalSavedFork

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalSavedFork Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hlen : h.outLen=p.chalLen) (A : Machine 3) (n : ℕ) :
    (experiment P p h pp I b A n).toOuterMeasure {v | ∃ i, v i=true} ≤
    A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  exact FSElGamalSavedFork.keyAverage P p h pp I b hlen A n
