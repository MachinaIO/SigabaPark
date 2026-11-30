import Definitions.Def_Foundations_GQIDStageCost
import Definitions.Def_Foundations_GQIDPassive
import Definitions.Def_Foundations_IDRelayCost
import Definitions.Def_Foundations_GQDirectCost
/-! # End-to-end uniform cost of the eavesdropping reduction for GQ
Every component is charged at its actual machine cost, including the bounded
public simulation of transcript queries and the clock for the verifier relay. -/
namespace Foundations.GQIDSecurityCost
open SigabaNeo MerkleBounds GQIDPassive GQIDPassiveTape
structure Inputs where
  p : ID.Params
  k : ℕ
  h : ℕ
  n : ℕ
  e : ℕ
  s : ℕ
  A : Machine 4
def size (i : Inputs) := (ID.paramsWord i.p).length+i.k+i.h+i.s+i.e.size+i.A.cost
abbrev P := Poly size
theorem uniform : ∃ K d : ℕ, ∀ i : Inputs,
    (GQDirectTape.inverter i.p (i.k+1) i.h i.n i.e (relay i.p i.k i.h i.n i.e i.s i.A)).cost≤
      K*(size i+1)^d := by
  let header (i : Inputs) := (ID.paramsWord i.p).length
  let M (i : Inputs) := (sampler (header i) i.k i.h i.n i.e i.s).M
  let I (i : Inputs) := GQIDImpl.impl i.p i.k i.h i.n i.e i.s
  let V (i : Inputs) := (I i).machine ID.Alg.verify1
  have dims : P header ∧ P (fun i => i.k+1) ∧ P Inputs.h ∧ P (fun i => i.e.size) ∧ P (fun i => i.A.cost) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals apply linear;intro i;simp only [size,header];omega
  obtain ⟨pw,w,h,e,a⟩ := dims
  obtain ⟨C,d,c⟩ := GQIDStageCost.uniform
  have full : P (fun i => ID.cost (I i)+(M i).cost) := by
    refine ⟨C,d,fun i => (c i.p i.k i.h i.n i.e i.s).trans ?_⟩
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;unfold size;omega
  have m := full.of_le (f:=fun i => (M i).cost) (fun i => Nat.le_add_left ..)
  have v : P (fun i => (V i).time) := by
    apply full.of_le
    intro i
    have le : (V i).time≤(V i).time+(V i).descLen := Nat.le_add_right ..
    exact (le.trans (Finset.single_le_sum (f:=fun j : ID.Alg => ((I i).machine j).time+((I i).machine j).descLen)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ID.Alg.verify1))).trans (Nat.le_add_right ..)
  have len : P (fun i => SigmaShares.limbs2 (header i) (i.k+1)) :=
    (((MerkleBounds.const 2).mul pw).add ((MerkleBounds.const 2).mul w)).add (MerkleBounds.const 2)
  have tm := m.of_le (f:=fun i => (M i).time) (fun _ => Nat.le_add_right ..)
  have L := (tm.add ((MerkleBounds.const 2).mul v)).add (MerkleBounds.const 4)
  obtain ⟨K,j,b⟩ := IDRelayCost.uniform
  have R : P (fun i => (relay i.p i.k i.h i.n i.e i.s i.A).cost) :=
    ((MerkleBounds.const K).mul (((((m.add len).add L).add a).add (MerkleBounds.const 1)).pow j)).of_le
      (fun i => b ..)
  obtain ⟨D,t,last⟩ := GQDirectCost.uniform
  exact ((MerkleBounds.const D).mul (((((w.add h).add e).add R).add (MerkleBounds.const 1)).pow t)).of_le
    (fun i => last ⟨i.p,i.k+1,i.h,i.n,i.e,relay i.p i.k i.h i.n i.e i.s i.A⟩)
end Foundations.GQIDSecurityCost
