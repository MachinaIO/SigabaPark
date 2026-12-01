import Definitions.Def_Foundations_SigmaReplayInitialized

open Foundations Foundations.SigmaReplayInitialized
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaReplayTapeLayout SigmaReplayJobPreparation SigmaReplaySelectedQueue
open SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaSchedule MerkleBounds

theorem solution :
∃ K d : ℕ,∀ x c,(machine x c).cost≤K*(SigmaReplaySelectedQueue.size x+c+1)^d := by
  exact Foundations.SigmaReplayInitialized.uniform
