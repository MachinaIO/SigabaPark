import Definitions.Def_Foundations_ParallelLiveTag

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open SigabaNeo.Lattices.Algo (val)
open Foundations.ParallelLiveTag

theorem solution (w p t n L : ℕ) (E : Machine) (A : Machine 1) (x : W) :
    let P := ParallelInnerTag.post A.time n L E
    let D := relay n L E A
    let V := vector w n L E A
    let T := (Fetch.fetch V).time
    let M := ParallelLiveOffset.machine w p (ParallelLiveRelay.cap t T)
    let H := ParallelRuntimeVector.port D.time (2*w) n L
    (machine w p t n L E A x).cost≤
      (InlineFwd.fwdFactor0 (ParallelLiveRelay.ports M t T n x) (ParallelLiveRelay.clock M t T n x) (n+x.length) 0*
        InlineFwd.wsFactor 0)*(111*((InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (L*n) 0*
          InlineFwd.wsFactor 0)*(ParallelReplyRelay.factor P A.time (L*n)*A.cost))) := by
  exact Foundations.ParallelLiveTag.cost w p t n L E A x
