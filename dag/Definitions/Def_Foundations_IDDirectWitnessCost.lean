import Definitions.Def_Foundations_IDDirectWitness
import Definitions.Def_Foundations_GQDirectCost
/-! # Uniform machine bound for direct identification with a supplied extractor -/
namespace Foundations.IDDirectWitnessCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo GQDirectTape SigmaShares ShamirRoot
open RSAHashStages RSAHashWires GQCost MerkleBounds GQDirectCost
attribute [local irreducible] replay
theorem uniform : ∃ K d : ℕ,∀ p w h (A : Machine 3) (E : Machine),
    (IDDirectWitness.machine p w h A E).cost≤K*(w+h+A.cost+E.cost+1)^d := by
  have w : GQDirectCost.P Inputs.w := linear (fun i => by unfold GQDirectCost.size;omega)
  have initial : GQDirectCost.P (fun i => (routeN i.w [] (tuple [.input])).M.cost) := by
    have ww : GQDirectCost.P (fun i => width i.w [] (tuple [.input])) := by
      simp only [width,tuple];with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    exact (wire w ww).of_le (fun _ => Stage.cost _)
  have saveP : GQDirectCost.P (fun i => (save [i.w] (.reg 0) (SigmaParallel.stage (replay i.p i.w i.h i.A))).M.cost) := by
    apply Poly.of_le (g:=fun i : Inputs => (save [i.w] (.reg 0) (SigmaParallel.stage (replay i.p i.w i.h i.A))).bound) _ (fun _ => Stage.cost _)
    apply sv _ _ _ ?_ ?_ replayP
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,b⟩ := (((MerkleBounds.const 500000).mul initial).mul ((MerkleBounds.const 500000).mul saveP))
  refine ⟨K,d+1,fun p w h A E => ?_⟩
  let i : Inputs := ⟨p,w,h,0,0,A⟩
  have B := b i
  let X := w+h+A.cost+E.cost+1
  have up : GQDirectCost.size i+1≤X := by simp [i,GQDirectCost.size,X]
  have ce : E.cost≤X := by unfold X;omega
  let R := routeN w [] (tuple [.input])
  let S := save [w] (.reg 0) (SigmaParallel.stage (replay p w h A))
  change 500000*R.M.cost*(500000*S.M.cost)≤_ at B
  have sc : (seq S (SigmaParallel.stage E)).M.cost ≤500000*S.M.cost*E.cost := Machine.cost_andThenLin_le_mul ..
  calc (IDDirectWitness.machine p w h A E).cost ≤500000*R.M.cost*(seq S (SigmaParallel.stage E)).M.cost := Machine.cost_andThenLin_le_mul ..
    _ ≤500000*R.M.cost*(500000*S.M.cost*E.cost) := Nat.mul_le_mul_left _ sc
    _ = (500000*R.M.cost*(500000*S.M.cost))*E.cost := by ring
    _ ≤ (K*X^d)*X := Nat.mul_le_mul (B.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up d))) ce
    _ = _ := by rw [pow_succ];simp [X,Nat.mul_assoc]
end Foundations.IDDirectWitnessCost
