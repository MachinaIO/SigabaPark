import Definitions.Def_Foundations_SigmaParsedLogCost

namespace Foundations.SigmaParsedReplayCost
open SigabaNeo Cslib ShamirRoot MerkleBounds RSAHashStages RSAHashWires SigmaAdaptiveOnlineCost
open SigmaAdaptiveSchedule (Config)
open SigmaParsedReplay
open SigmaOrRawClockRules
local macro "arith" : tactic => `(tactic|
  with_reducible repeat' first | assumption | exact SigmaAdaptiveOnlineCost.g | exact SigmaAdaptiveOnlineCost.n |
    exact SigmaAdaptiveOnlineCost.b | exact SigmaAdaptiveOnlineCost.r | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul)
theorem uniform : ∃ K d : ℕ,∀ c : Config,(machine c).cost≤K*(size c+1)^d := by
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
  have routed : P (fun c => (splitFields c).bound) := by
    apply GQCost.rt (fun c => payload c::wsizes c) order
    all_goals simp only [wsizes,order,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals try arith
    all_goals first | apply Poly.add | apply Poly.mul | apply Poly.of_le _ (fun _ => min_le_left ..) | apply Poly.of_le _ (fun _ => Nat.sub_le ..)
    all_goals arith
  exact chain (z:=size) (fun c => (keep c).M) _ (stageCost keep kept)
    (chain (z:=size) (fun c => (splitFields c).M) SigmaAdaptiveOnline.machine (stageCost splitFields routed) SigmaAdaptiveOnlineCost.uniform)
end Foundations.SigmaParsedReplayCost
