import Definitions.Def_Foundations_ParallelInnerRuntime

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open ParallelRuntimeVector (host bytes)
open ParallelRuntimeQuery (W)
open Foundations.ParallelInnerRuntime

theorem solution (w p k n L : ℕ) (A : Machine 1) (g : W → W) (width : ∀ q,(g q).length≤n) (x : W) :
    let V := ParallelRuntimeVector.machine (2*w) n L A
    let M := ParallelOffsetCompiler.evaluator w p k
    (machine w p k n L A).cost ≤ KeyedMachineRelay.overhead M V.time M.time n*V.cost ∧
    (machine w p k n L A).runWith (host g) x () =
      A.runWith (host (bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p k) L)) x () := by
  exact Foundations.ParallelInnerRuntime.masked w p k n L A g width x
