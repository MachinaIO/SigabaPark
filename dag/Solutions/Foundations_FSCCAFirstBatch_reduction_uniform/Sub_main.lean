import Definitions.Def_Foundations_FSCCAFirstBatch

open Foundations SigabaNeo Cslib
open Foundations.FSCCAFirstBatch Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution {α : Type} (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (L : Batch) (P : Split.Prog Query Word α) (s : Session) :
    (walk (observed h p I b pk L) P (s,none)).map summary = stop h p I b pk P s := by
  exact FSCCAFirstBatch.joint h p I b pk L P s
