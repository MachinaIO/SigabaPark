import Definitions.Def_Foundations_SigmaORView

/-! # Uniform cost of the composition interfaces
The scale counts the input and output widths of both branches and the costs
of both component algorithms. Constants are independent of these quantities. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Foundations.SigmaSharesCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigmaShares SigmaORView
open GQCost MerkleBounds RSAHashWires RSAHashStages ShamirRoot

structure Inputs where
  u : ℕ
  v : ℕ
  h : ℕ
  a : ℕ
  b : ℕ
  j : ℕ
  k : ℕ
  M : Machine
  N : Machine
def size (i : Inputs) := i.u+i.v+i.h+i.a+i.b+i.j+i.k+i.M.cost+i.N.cost
abbrev P := Poly size
theorem coord : P Inputs.u ∧ P Inputs.v ∧ P Inputs.h ∧ P Inputs.a ∧ P Inputs.b ∧ P Inputs.j ∧ P Inputs.k ∧
    P (fun i => i.M.cost) ∧ P (fun i => i.N.cost) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply linear <;> intro i <;> unfold size <;> omega

abbrev R (i : Inputs) := limbs2 i.a i.j
abbrev S (i : Inputs) := limbs2 i.b i.k
theorem lens {a b : Inputs → ℕ} (ha : P a) (hb : P b) : P (fun i => limbs2 (a i) (b i)) :=
  ((((MerkleBounds.const 2).mul ha).add ((MerkleBounds.const 2).mul hb)).add (MerkleBounds.const 2))

theorem parallelP {r s : Inputs → ℕ} (hr : P r) (hs : P s) :
    P (fun i => (SigmaParallel.parallel (branchWidth i.u i.h) (branchWidth i.v i.h) (r i) (s i) i.M i.N).M.cost) := by
  obtain ⟨hu,hv,hh,_,_,_,_,hm,hn⟩ := coord
  obtain ⟨C,d,unif⟩ := SigmaParallel.uniform
  let i' := fun i : Inputs => (⟨branchWidth i.u i.h,branchWidth i.v i.h,r i,s i,i.M,i.N⟩ : SigmaParallel.Args)
  have a : P (fun i => branchWidth i.u i.h) := (hu.add ((MerkleBounds.const 2).mul hh)).add (MerkleBounds.const 1)
  have b : P (fun i => branchWidth i.v i.h) := (hv.add ((MerkleBounds.const 2).mul hh)).add (MerkleBounds.const 1)
  exact ((MerkleBounds.const C).mul (((((((a.add b).add hr).add hs).add hm).add hn).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => unif (i' i))

theorem andP {r s : Inputs → ℕ} (hr : P r) (hs : P s) : P (fun i => (andStage i.u i.v i.h (r i) (s i) i.M i.N).bound) := by
  obtain ⟨hu,hv,hh,_⟩ := coord
  apply sqStage (rt _ _ ?_ ?_) (parallelP hr hs)
  all_goals simp only [bytes,width,tuple,fan,args,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem xorP : P (fun i => (xorStage i.h).bound) := by
  have h := coord.2.2.1
  have op : P (fun i => (OTP.otpMachine 0 i.h).cost) := by
    have cost (w : ℕ) : (OTP.otpMachine 0 w).cost=OTP.clock (OTP.inLen 0 w)+OTP.descLenOTP := by
      rw [OTP.otpMachine,Kit.cost_machineC];rfl
    simp only [cost,OTP.clock,OTP.inLen]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  apply sqStage op (rt _ _ ?_ ?_)
  all_goals simp only [bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem orP {r s : Inputs → ℕ} (hr : P r) (hs : P s) : P (fun i => (orStage i.u i.v i.h (r i) (s i) i.M i.N).bound) := by
  obtain ⟨hu,hv,hh,_⟩ := coord
  apply sqStage (sv _ _ _ ?_ ?_ xorP) (sqStage (rt _ _ ?_ ?_) (parallelP hr hs))
  all_goals simp only [bytes,width,tuple,fan,args,xorArg,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem simulationP : P (fun i => (simulator i.u i.v i.h i.a i.b i.j i.k i.M i.N).bound) := by
  obtain ⟨hu,hv,hh,ha,hb,hj,hk,_⟩ := coord
  have r : P R := lens ha hj
  have s : P S := lens hb hk
  have rs := lens r s
  have source : P (fun i => (coins i.h).bound) :=
    (MerkleBounds.const GGMHM.KM).mul ((((MerkleBounds.const 3).mul hh).add (MerkleBounds.const 2)).pow 2)
  apply sqStage (sv _ _ _ ?_ ?_ source) (sqStage (sv _ _ _ ?_ ?_ (orP r s))
    (sqStage (rt _ _ ?_ ?_) (rt _ _ ?_ ?_)))
  all_goals simp only [bytes,width,tuple,reorder,unpacked,arrange,firstField,secondField,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem uniform : ∃ K d : ℕ, ∀ i : Inputs,
    (seq (andStage i.u i.v i.h 3 3 i.M i.N) verdict).M.cost +
    (seq (orStage i.u i.v i.h 3 3 i.M i.N) verdict).M.cost +
    (simulator i.u i.v i.h i.a i.b i.j i.k i.M i.N).M.cost ≤ K*(size i+1)^d := by
  have h3 : P (fun _ => 3) := MerkleBounds.const _
  have endP : P (fun _ => verdict.bound) := MerkleBounds.const _
  have total := ((sqStage (andP h3 h3) endP).add (sqStage (orP h3 h3) endP)).add simulationP
  exact total.of_le (fun i => Nat.add_le_add (Nat.add_le_add (Stage.cost _) (Stage.cost _)) (Stage.cost _))
end Foundations.SigmaSharesCost
