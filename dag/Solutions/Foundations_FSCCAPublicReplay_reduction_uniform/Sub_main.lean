import Definitions.Def_Foundations_FSCCAPublicReplay

open Foundations SigabaNeo Cslib
open Foundations.FSCCAPublicReplay Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (L : Batch) (f : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) (n : ℕ) :
    (FSReplayFailure.joint h.outLen n (paths h p I b pk L f A s)
      (fun _ => FSSavedRows.cont (observed h p I b pk dummy) (FSCCASaved.fresh h)
        FSCCASaved.install (FSCCASaved.select f))).toOuterMeasure
      {v | ∃ i, v i=true} ≤ A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  exact FSCCAPublicReplay.failure h p I b pk L f A s n
