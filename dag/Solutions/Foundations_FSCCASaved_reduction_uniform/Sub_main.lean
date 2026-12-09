import Definitions.Def_Foundations_FSCCASaved

open Foundations SigabaNeo Cslib
open Foundations.FSCCASaved Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (batch : Batch) (readResponse : Word → Word → List Word → Option Word)
    (A : Machine 3) (s : Session) (i : Fin A.time) :
    (paths h p I b pk batch readResponse A s).map (fun path => path i) =
    (pause (observed h p I b pk batch) (A.machine.runOracle A.time (PKE.view p pk)) (s,none) i.val).bind
      fun cut => (FSMultiReplay.row h.outLen
        (FSSavedRows.cont (observed h p I b pk batch) (fresh h) install (select readResponse) cut)).map (cut,·) := by
  exact FSCCASaved.coupling h p I b pk batch readResponse A s i
