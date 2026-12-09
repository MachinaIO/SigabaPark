import Definitions.Def_Foundations_GQProverInverter
import Definitions.Def_Foundations_SigmaProverCost

/-! # Uniform cost of the actual RSA two-stage prover reduction -/
set_option maxRecDepth 8192
namespace Foundations.GQProverCost
open SigabaNeo SigabaNeo.Tape GQProverInverter SigmaShares ShamirRoot GQTape
open RSAHashStages RSAHashWires GQCost MerkleBounds
structure Args where
  w : ℕ
  v : ℕ
  h : ℕ
  n : ℕ
  e : ℕ
  A : Machine
  M : Machine
def size (i : Args) := i.w+i.v+i.h+i.e.size+i.A.cost+i.M.cost
abbrev P := Poly size
theorem coords : P Args.w ∧ P Args.v ∧ P Args.h ∧ P (fun i => i.e.size) ∧ P (fun i => i.A.cost) ∧ P (fun i => i.M.cost) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply linear <;> intro i <;> unfold size <;> omega
theorem setupP : P (fun i => (setup i.w i.v i.A).bound) := by
  obtain ⟨hw,hv,hh,he,ha,hm⟩ := coords
  have l : P (fun i => limbs2 i.w i.v) :=
    (((MerkleBounds.const 2).mul hw).add ((MerkleBounds.const 2).mul hv)).add (MerkleBounds.const 2)
  have en : P (fun i => width i.w [] (tuple [.input])) := by
    simp only [width,tuple]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  unfold setup
  apply sqStage (wire hw en) (sqStage (sv _ _ _ ?_ ?_ ha) (rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,tuple,setupArg,firstField,secondField,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add

theorem finishP : P (fun i => (GQMachineRewind.finish i.w i.n i.e).cost) := by
  obtain ⟨hw,_,_,he,_,_⟩ := coords
  have j : P (fun i => (GQMachineRewind.joiner i.w).bound) := by
    apply rt
    all_goals simp only [GQMachineRewind.packetLen,GQChecked.sizes,bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,H⟩ := GQCheckedFork.uniform
  have ex : P (fun i => (GQCheckedFork.recover i.w i.n i.e).M.cost) :=
    ((MerkleBounds.const K).mul (((hw.add he).add (MerkleBounds.const 1)).pow d)).of_le (fun i => H ..)
  have jc : P (fun i => (GQMachineRewind.joiner i.w).M.cost) := j.of_le (fun _ => Stage.cost _)
  exact (((MerkleBounds.const 500000).mul jc).mul ex).of_le (fun i => Machine.cost_andThenLin_le_mul ..)

theorem uniform : ∃ K d : ℕ, ∀ i : Args, (inverter i.w i.v i.h i.n i.e i.A i.M).cost ≤ K*(size i+1)^d := by
  obtain ⟨hw,hv,hh,he,ha,hm⟩ := coords
  have l : P (fun i => limbs2 i.w i.w) :=
    (((MerkleBounds.const 2).mul hw).add ((MerkleBounds.const 2).mul hw)).add (MerkleBounds.const 2)
  have p : P (fun i => i.w-i.h) := hw.of_le (fun _ => Nat.sub_le ..)
  have a : P (fun i => (setup i.w i.v i.A).M.cost) := setupP.of_le (fun _ => Stage.cost _)
  obtain ⟨K,d,H⟩ := SigmaProverCost.uniform
  exact ((MerkleBounds.const K).mul (((((((((p.add l).add hv).add hh).add hw).add a).add hm).add finishP).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => H ⟨i.w-i.h,limbs2 i.w i.w,i.v,i.h,i.w,(setup i.w i.v i.A).M,i.M,GQMachineRewind.finish i.w i.n i.e⟩)
end Foundations.GQProverCost
