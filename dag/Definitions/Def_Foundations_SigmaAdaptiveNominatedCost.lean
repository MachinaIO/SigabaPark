import Definitions.Def_Foundations_SigmaAdaptiveNominated

namespace Foundations.SigmaAdaptiveNominatedCost
open SigabaNeo Cslib ShamirRoot SigmaAdaptiveNominated MerkleBounds SigmaAdaptiveOnlineCost RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config)
local macro "arith" : tactic => `(tactic|
  repeat' first | with_reducible assumption | with_reducible exact SigmaAdaptiveOnlineCost.g | with_reducible exact SigmaAdaptiveOnlineCost.n |
    with_reducible exact SigmaAdaptiveOnlineCost.b | with_reducible exact SigmaAdaptiveOnlineCost.r |
    with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul)
theorem price : P (fun c => (record c).bound) := by
  let cfg := fun c : Config => (⟨c.A,c.x,c.i.g,c.i.B,c.h⟩ : SigmaBookBitmapCost.Arg)
  have cz : P (fun c => SigmaBookBitmapCost.size (cfg c)) := (((a.add x).add g).add b).add h
  have bk := SigmaOrRawClockRules.substitute (z:=size) (sz:=SigmaBookBitmapCost.size)
    (fun i => (SigmaBookBitmap.bitmap i.A i.input i.g i.B i.h).cost) cfg SigmaBookBitmapCost.uniform cz
  apply GQCost.sv widths (fun _ => tapes) (fun c => SigmaParallel.stage (recorder c))
  · simp only [widths,bytes,List.sum_nil,List.sum_cons,List.length_nil,List.length_cons];arith
  · simp only [widths,tapes,bytes,width,tuple,List.sum_nil,List.sum_cons,List.length_nil,List.length_cons,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some];arith
  · exact bk
theorem reorder : P (fun c => (routeFlags c).bound) := by
  apply GQCost.rt (fun c => c.i.B::widths c) (fun _ => order)
  all_goals simp only [widths,bytes,order,tuple,width,List.sum_cons,List.sum_nil,List.length_nil,List.length_cons,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  all_goals arith
theorem uniform : ∃ K d : ℕ,∀ c : Config,(SigmaAdaptiveNominated.machine c).cost≤K*(size c+1)^d := by
  have last := SigmaOrRawClockRules.chain (z:=size) (fun c => (routeFlags c).M) SigmaAdaptiveOnline.machine
    (SigmaOrRawClockRules.stageCost (z:=size) routeFlags reorder) SigmaAdaptiveOnlineCost.uniform
  exact SigmaOrRawClockRules.chain (z:=size) (fun c => (record c).M) (fun c => (routeFlags c).M.andThenLin (SigmaAdaptiveOnline.machine c))
    (SigmaOrRawClockRules.stageCost (z:=size) record price) last
end Foundations.SigmaAdaptiveNominatedCost
