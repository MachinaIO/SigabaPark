import Definitions.Def_Foundations_ParallelInnerTag

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open Foundations.ParallelInnerTag

theorem solution (w p k n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W) (width : ∀ x,(f x).length≤n) (x : W) :
    (machine w p k n L E A).runWith (host f) x ()=A.runWith (oracle w p k n L A.time E f) x () := by
  exact Foundations.ParallelInnerTag.run w p k n L E A f width x
