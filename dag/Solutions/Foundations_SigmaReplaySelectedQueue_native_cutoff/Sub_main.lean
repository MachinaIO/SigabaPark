import Definitions.Def_Foundations_SigmaReplaySelectedQueue

open Foundations Foundations.SigmaReplaySelectedQueue
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaSessionInitTape SigmaSessionFiberQueue SigmaSchedule
open SigmaReplayLoop SigmaReplayCutoff SigmaReplayQueue SigmaReplayClosedQueue MerkleBounds


theorem solution (x : Config) (l : Layout x) (R : Recorder x l) (hp : 0<x.B) (hk : x.clock≤2^x.h) :
    busyBound (params x) R.selected (enc l) := by
  exact Foundations.SigmaReplaySelectedQueue.cutoff x l R hp hk
