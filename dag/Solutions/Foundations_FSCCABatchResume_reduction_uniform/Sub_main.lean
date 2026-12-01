import Definitions.Def_Foundations_FSCCABatchResume

open Foundations
open Cslib SigabaNeo ROM FSSavedRun FSCCASaved FSCCAFirstBatch FiatShamirROMParallelCCA
open Foundations.FSCCABatchResume

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word) {α : Type} (L : Batch) (P : Prog α) (s : Session) :
    (pause h p I b pk P s).bind (finish h p I b pk (fun _ => L))=
      ProbOracleComp.runWith (handler h p I b pk L) P s := by
  apply FSCCABatchResume.full <;> assumption
