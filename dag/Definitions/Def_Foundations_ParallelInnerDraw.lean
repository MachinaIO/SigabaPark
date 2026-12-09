import Definitions.Def_Foundations_ParallelInnerTag
import Definitions.Def_Foundations_ParallelMaskDraw

/-! One binary draw per adaptive PMAC execution with a fully compiled inner-oracle continuation. -/
namespace Foundations.ParallelInnerDraw
open SigabaNeo Cslib HashComposeMachineView
open ParallelRuntimeVector (host)
noncomputable def test {p : ℕ} [NeZero p] (w n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W) (x : W) (k : ZMod p) :=
  ((ParallelInnerTag.machine w p k.val n L E A).runWith (host f) x ()).map (fun z => MAC.Accepts z.1)
theorem sampled {p : ℕ} [Fact p.Prime] (t w n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W)
    (width : ∀ x,(f x).length≤n) (x : W) :
    let draw := BonehBoyen.Sampler.machine p t 0
    let trial := (draw.run []).bind (ParallelMaskDraw.resume (test (p:=p) w n L E A f x))
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).bind fun k =>
      (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E f) x ()).map (fun z => MAC.Accepts z.1)
    draw.cost≤BonehBoyen.Sampler.costBound p t 0 ∧ |prob trial (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  dsimp only
  let K := test (p:=p) w n L E A f x
  have h := ParallelMaskDraw.law t 0 [] (by simp) K
  refine ⟨h.1,?_⟩
  rw [h.2]
  have ideal : ((Probability.PMF.uniformOfFintype (ZMod p)).bind K)=
      (Probability.PMF.uniformOfFintype (ZMod p)).bind (fun k =>
        (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E f) x ()).map (fun z => MAC.Accepts z.1)) := by
    apply congrArg (PMF.bind _);funext k
    exact congrArg (PMF.map (fun z => MAC.Accepts z.1)) (ParallelInnerTag.run w p k.val n L E A f width x)
  rw [←ideal]
  exact ParallelSessionMask.distance t K
end Foundations.ParallelInnerDraw
