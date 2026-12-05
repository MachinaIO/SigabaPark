import Definitions.Def_Foundations_FSStatementSimulator
import Definitions.Def_Foundations_GQCost

/-! Uniform bit cost of a whole statement-only proof request, including the shared ROM state. -/
namespace Foundations.FSStatementBudget
open SigabaNeo Cslib SigmaProtocol SigmaVariableRelay SigmaShares MerkleBounds ShamirRoot RSAHashStages RSAHashWires GQCost
structure Args where
  J : Impl sig
  N : ℕ
  pw : List Bool
  Y : ℕ
  h : ℕ
noncomputable def size (i : Args) := i.pw.length+0+i.Y+i.h+(i.J.machine Alg.simulate).cost+i.N
abbrev B := Poly size
private theorem dim0 : B (fun i => i.pw.length) := linear (fun i => by unfold size;omega)
private theorem dim2 : B (fun i => i.Y) := linear (fun i => by unfold size;omega)
private theorem dim3 : B (fun i => i.h) := linear (fun i => by unfold size;omega)
private theorem dim6 : B (fun i => (i.J.machine Alg.simulate).cost) := linear (fun i => by unfold size;omega)
noncomputable abbrev ad (i : Args) := adapter i.J i.pw 0 i.Y i.h
noncomputable abbrev sampler (i : Args) := IDFixedChallengeRelay.publicSampler 0 i.Y i.h (ad i)
open SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM SigmaVariablePacket
private theorem packet (N : ℕ) : (SigmaVariablePacket.machine N).cost≤KM*(200*(N+1))^2 := by
  apply (cost_parseM_le _ (shape N).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [core,good,bad,frmL,nop,pcount,pcount_rdN,pcount_frmN];omega
private theorem adapterB : B (fun i => (ad i).cost) := by
  have time := dim6.of_le (f:=fun i => (i.J.machine Alg.simulate).time) (fun _ => Nat.le_add_right ..)
  have capacity := ((time.add (MerkleBounds.const 0)).add dim2).add dim3
  have post : B (fun i => (SigmaVariablePacket.machine (cap i.J 0 i.Y i.h)).cost) :=
    ((MerkleBounds.const KM).mul (((MerkleBounds.const 200).mul (capacity.add (MerkleBounds.const 1))).pow 2)).of_le (fun i => packet _)
  have pre : B (fun i => (save [i.h,0,i.Y] (tuple [.literal i.pw,.reg 2,.reg 0]) (SigmaParallel.stage (i.J.machine Alg.simulate))).bound) := by
    apply sv _ _ _ ?_ ?_ dim6
    all_goals simp only [bytes,width,tuple,firstField,secondField,limbs2,List.length_nil,List.length_cons,List.sum_nil,List.sum_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | exact dim0 | exact dim2 | exact dim3 | exact dim6 | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact (((MerkleBounds.const 500000).mul (pre.of_le (fun _ => Stage.cost _))).mul post).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
private theorem samplerB : B (fun i => (sampler i).cost) := by
  have coin : B (fun i => (SigmaORView.coins i.h).bound) :=
    (MerkleBounds.const GGMHM.KM).mul ((((MerkleBounds.const 3).mul dim3).add (MerkleBounds.const 2)).pow 2)
  have start : B (fun i => (save [0,i.Y] (.literal []) (SigmaORView.coins i.h)).bound) := by
    apply sv _ _ _ ?_ ?_ coin
    all_goals simp only [bytes,width,tuple,firstField,secondField,limbs2,List.length_nil,List.length_cons,List.sum_nil,List.sum_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | exact dim0 | exact dim2 | exact dim3 | exact dim6 | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact (((MerkleBounds.const 500000).mul (start.of_le (fun _ => Stage.cost _))).mul
    adapterB).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
theorem uniform : ∃ K d : ℕ, ∀ i : FSStatementBudget.Args,
    (FSStatementSimulator.host (FSStatementSimulator.sample i.J i.pw i.Y i.h) i.N).cost ≤ K*(FSStatementBudget.size i+1)^d := by
  have n : B (fun i => i.N) := linear (fun i => by unfold size;omega)
  have t := samplerB.of_le (f:=fun i => (sampler i).time) (fun _ => Nat.le_add_right ..)
  have carry := ((MerkleBounds.const 4).mul n).add (MerkleBounds.const 15921400)
  have lim := (n.add ((MerkleBounds.const 2).mul t)).add (MerkleBounds.const 1)
  have write := (MerkleBounds.const (500000^2)).mul (((MerkleBounds.const KM).mul
    (((MerkleBounds.const 10000).mul (lim.add (MerkleBounds.const 1))).pow 2)).pow 3)
  exact (((MerkleBounds.const 500000).mul (carry.mul samplerB)).mul write).of_le
    (fun i => FSStatementSimulator.host_cost _ _)
end Foundations.FSStatementBudget
