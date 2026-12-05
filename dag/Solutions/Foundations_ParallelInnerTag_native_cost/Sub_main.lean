import Definitions.Def_Foundations_ParallelInnerTag

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open Foundations.ParallelInnerTag

theorem solution (w p k n L : ℕ) (E : Machine) (A : Machine 1) :
    let P := post A.time n L E
    let D := ParallelReplyRelay.machine P A (L*n)
    let V := ParallelRuntimeVector.machine (2*w) n L D
    let M := ParallelOffsetCompiler.evaluator w p k
    let H := ParallelRuntimeVector.port D.time (2*w) n L
    (machine w p k n L E A).cost≤KeyedMachineRelay.overhead M V.time M.time n*
      ((InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (L*n) 0*InlineFwd.wsFactor 0)*
        (ParallelReplyRelay.factor P A.time (L*n)*A.cost)) := by
  exact Foundations.ParallelInnerTag.cost w p k n L E A
