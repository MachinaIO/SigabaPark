import Definitions.Def_Foundations_ParallelInnerDraw

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib HashComposeMachineView
open ParallelRuntimeVector (host)
open Foundations.ParallelInnerDraw

theorem solution {p : ℕ} [Fact p.Prime] (t w n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W)
    (width : ∀ x,(f x).length≤n) (x : W) :
    let draw := BonehBoyen.Sampler.machine p t 0
    let trial := (draw.run []).bind (ParallelMaskDraw.resume (test (p:=p) w n L E A f x))
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).bind fun k =>
      (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E f) x ()).map (fun z => MAC.Accepts z.1)
    draw.cost≤BonehBoyen.Sampler.costBound p t 0 ∧ |prob trial (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  exact Foundations.ParallelInnerDraw.sampled t w n L E A f width x
