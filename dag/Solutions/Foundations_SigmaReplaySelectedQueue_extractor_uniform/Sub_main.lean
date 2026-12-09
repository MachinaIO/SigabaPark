import Definitions.Def_Foundations_SigmaReplaySelectedQueue

open Foundations Foundations.SigmaReplaySelectedQueue
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaSessionInitTape SigmaSessionFiberQueue SigmaSchedule
open SigmaReplayLoop SigmaReplayCutoff SigmaReplayQueue SigmaReplayClosedQueue MerkleBounds

theorem solution :
∃ K d : ℕ,∀ x : Config,(extractor x).cost≤K*(size x+1)^d := by
  exact Foundations.SigmaReplaySelectedQueue.uniform
