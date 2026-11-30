import Definitions.Def_Foundations_SigmaProverFork
import Definitions.Def_Foundations_GQCost

/-! # Uniform cost of replay from a saved prover state
The prefix width, private state width, challenge and response widths, padding
and all three independently supplied algorithm costs enter the same bound. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaProverCost
open SigabaNeo SigabaNeo.Tape SigmaProverFork SigmaShares SigmaORView
open ShamirRoot GQCost MerkleBounds GQTape RSAHashStages RSAHashWires
structure Args where
  p : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  r : ℕ
  A : Machine
  M : Machine
  F : Machine
def size (i : Args) := i.p+i.u+i.v+i.h+i.r+i.A.cost+i.M.cost+i.F.cost
abbrev P := Poly size
theorem fields : P Args.p ∧ P Args.u ∧ P Args.v ∧ P Args.h ∧ P Args.r ∧ P (fun i => i.A.cost) ∧
    P (fun i => i.M.cost) ∧ P (fun i => i.F.cost) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply linear <;> intro i <;> unfold size <;> omega

theorem contP : P (fun i => (continuation i.p i.u i.v i.h i.r i.M).bound) := by
  obtain ⟨hp,hu,hv,hh,hr,_,hm,_⟩ := fields
  have coinsP : P (fun i => (coins i.h).bound) :=
    (MerkleBounds.const GGMHM.KM).mul ((((MerkleBounds.const 3).mul hh).add (MerkleBounds.const 2)).pow 2)
  unfold continuation
  apply sqStage (sv _ _ _ ?_ ?_ coinsP) (sqStage (sv _ _ _ ?_ ?_ hm) (rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,tuple,invoke,SigmaProverFork.emit,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.length_replicate]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add

theorem parP : P (fun i => (SigmaParallel.parallel (limbs2 i.u i.v) (limbs2 i.u i.v)
    (transcriptWidth i.p i.u i.h i.r) (transcriptWidth i.p i.u i.h i.r)
    (continuation i.p i.u i.v i.h i.r i.M).M (continuation i.p i.u i.v i.h i.r i.M).M).M.cost) := by
  obtain ⟨hp,hu,hv,hh,hr,_,_,_⟩ := fields
  have l : P (fun i => limbs2 i.u i.v) := ((((MerkleBounds.const 2).mul hu).add ((MerkleBounds.const 2).mul hv)).add (MerkleBounds.const 2))
  have t : P (fun i => transcriptWidth i.p i.u i.h i.r) := by
    unfold transcriptWidth
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  have m : P (fun i => (continuation i.p i.u i.v i.h i.r i.M).M.cost) := contP.of_le (fun _ => Stage.cost _)
  obtain ⟨K,d,H⟩ := SigmaParallel.uniform
  exact ((MerkleBounds.const K).mul (((((((l.add l).add t).add t).add m).add m).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => H ⟨_,_,_,_,_,_⟩)

theorem twiceP : P (fun i => (twice i.p i.u i.v i.h i.r i.M).bound) := by
  obtain ⟨_,hu,hv,_,_,_,_,_⟩ := fields
  unfold twice
  apply sqStage (rt _ _ ?_ ?_) parP
  all_goals simp only [bytes,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add

theorem uniform : ∃ K d : ℕ, ∀ i : Args,
    (inverter i.p i.u i.v i.h i.r i.A i.M i.F).cost ≤ K*(size i+1)^d := by
  obtain ⟨_,_,_,_,_,ha,_,hf⟩ := fields
  have t : P (fun i => (twice i.p i.u i.v i.h i.r i.M).M.cost) := twiceP.of_le (fun _ => Stage.cost _)
  apply (((MerkleBounds.const 500000).mul ha).mul (((MerkleBounds.const 500000).mul t).mul hf)).of_le
  intro i
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (Machine.cost_andThenLin_le_mul ..))
end Foundations.SigmaProverCost
