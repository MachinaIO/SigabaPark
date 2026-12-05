import Definitions.Def_Foundations_ParallelRuntimeTag

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelOffsetRelay (word)
open ParallelMessageTag (address)
open ParallelRuntimeFold (cap)
open ParallelRuntimeStages (first finish next)
open Foundations.ParallelRuntimeTag

theorem solution (w n p k L : ℕ) (H E : Machine) :
    (machine w n p k L H E).cost≤budget w n p k L H E := by
  exact Foundations.ParallelRuntimeTag.cost w n p k L H E
