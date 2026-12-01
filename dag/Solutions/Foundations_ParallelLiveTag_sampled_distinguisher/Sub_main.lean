import Definitions.Def_Foundations_ParallelLiveTag

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open SigabaNeo.Lattices.Algo (val)
open Foundations.ParallelLiveTag

theorem solution (w p t n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W)
    (width : ∀ q,(f q).length≤n) (x input : W) :
    (machine w p t n L E A x).runWith (host f) input ()=(uniformWord t).bind
      (fun k => A.runWith (oracle w p n L A.time E f k) x ()) := by
  exact Foundations.ParallelLiveTag.run w p t n L E A f width x input
