import Definitions.Def_Foundations_FSElGamalSavedFork

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalSavedFork Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (L : Batch) (A : Machine 3) (s : Session) (n : ℕ) :
    (FSReplayFailure.joint h.outLen n (paths h pp I b pk L (FSElGamalResponse.select P pk) A s)
      (fun _ => FSSavedRows.cont (observed h pp I b pk FSCCAPublicReplay.dummy) (fresh h)
        install (FSCCASaved.select (FSElGamalResponse.select P pk)))).toOuterMeasure
      {v | ∃ i, v i=true} ≤ A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  exact FSElGamalSavedFork.failure P h pp I b pk L A s n
