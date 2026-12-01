import Definitions.Def_Foundations_SigmaParsedLogCost

namespace Foundations.SigmaParsedReplayCost
open SigabaNeo Cslib ShamirRoot MerkleBounds RSAHashStages RSAHashWires SigmaAdaptiveOnlineCost
open SigmaAdaptiveSchedule (Config)
open SigmaParsedReplay
open SigmaOrRawClockRules
local macro "arith" : tactic => `(tactic|
  with_reducible repeat' first | assumption | exact SigmaAdaptiveOnlineCost.g | exact SigmaAdaptiveOnlineCost.n |
    exact SigmaAdaptiveOnlineCost.b | exact SigmaAdaptiveOnlineCost.r | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul)
theorem keepPrice : P (fun c => (keep c).bound) := by
  let cfg := fun c : Config => (⟨c.A,c.x,c.i.g,c.i.B,c.h⟩ : SigmaBookBitmapCost.Arg)
  have cz : P (fun c => SigmaBookBitmapCost.size (cfg c)) := (((a.add x).add g).add b).add h
  have log := substitute (z:=size) (sz:=SigmaBookBitmapCost.size)
    (fun i => (SigmaBookBitmap.logMachine i.A i.input i.g i.B i.h).cost) cfg logCost cz
  obtain ⟨K,d,H⟩ := SigmaReplayFixedWidth.uniform
  have pay : P payload := b.add (b.mul r)
  have rd : P (fun c => (read c).cost) :=
    (((MerkleBounds.const K).mul (((pay.add log).add (MerkleBounds.const 1)).pow d))).of_le (fun c => H _ _)
  have kept : P (fun c => (keep c).bound) := by
    apply GQCost.sv wsizes (fun _ => .input) (fun c => SigmaParallel.stage (read c))
    case ha => exact rd
    all_goals simp only [wsizes,width,bytes,List.sum_nil,List.sum_cons,List.length_nil,List.length_cons];arith
  exact kept
end Foundations.SigmaParsedReplayCost
