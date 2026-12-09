import Definitions.Def_Foundations_FSElGamalPublicBatch

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalPublicBatch Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (f : ROM.Word → ROM.Word → List ROM.Word → Option ROM.Word) (L : Batch) (A : Machine 3) (s : Session) (n : ℕ) :
    FSReplayFailure.joint h.outLen n (paths h p I b pk L f A s) (fun _ =>
      FSSavedRows.cont (observed h p I b pk FSCCAPublicReplay.dummy) (fresh h) install (FSCCASaved.select f)) =
    publicRun h p I b pk f A s n := by
  exact FSElGamalPublicBatch.joint h p I b pk f L A s n
