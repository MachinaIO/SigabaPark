import Definitions.Def_Foundations_SigmaReplaySelectedQueue

open Foundations Foundations.SigmaReplaySelectedQueue
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaSessionInitTape SigmaSessionFiberQueue SigmaSchedule
open SigmaReplayLoop SigmaReplayCutoff SigmaReplayQueue SigmaReplayClosedQueue MerkleBounds

theorem Foundations.SigmaReplaySelectedQueue.extractor_uniform :
∃ K d : ℕ,∀ x : Config,(extractor x).cost≤K*(size x+1)^d := by
  sorry
