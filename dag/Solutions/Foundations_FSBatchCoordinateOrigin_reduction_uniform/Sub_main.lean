import Definitions.Def_Foundations_FSBatchCoordinateOrigin

open Foundations
open SigabaNeo Cslib ROM FSCCASaved FSElGamalPublicBatch FSCCABatchResume FiatShamirROMParallelCCA
open Foundations.FSBatchCoordinateOrigin

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word) (P : Prog Word) (s : Session) (xs : List Word) (t : Session) (k : Word → Prog Word)
    (fs : Frames Word) (x c : Word)
    (mem : (Sum.inr (xs,t,k),fs)∈(FSCCABatchResume.pause h p I b pk P s).support)
    (hit : t.oracle.table.lookup x=some c) :
    s.oracle.table.lookup x=some c ∨ ∃ fr∈fs,publicAt h x c fr ∨ privateAt h p I b pk x c fr := by
  apply FSBatchCoordinateOrigin.origin <;> assumption
