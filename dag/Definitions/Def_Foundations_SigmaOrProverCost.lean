import Definitions.Def_Foundations_SigmaOrHonest
import Definitions.Def_Foundations_SigmaOrResponse

/-! # Uniform costs for both honest OR prover branches -/
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Foundations.SigmaOrProverCost
open SigabaNeo SigabaNeo.Tape SigmaSharesCost SigmaShares SigmaORView
open GQTape ShamirRoot RSAHashStages RSAHashWires GQCost MerkleBounds

theorem moved (left : Bool) : SigmaSharesCost.P (fun i => (SigmaAndHonest.commit (if left then i.u else branchWidth i.u i.h)
    (if left then branchWidth i.v i.h else i.v) i.a i.b i.j i.k i.M i.N).M.cost) := by
  obtain ⟨hu,hv,hh,ha,hb,hj,hk,hm,hn⟩ := SigmaSharesCost.coord
  have uw : SigmaSharesCost.P (fun i => branchWidth i.u i.h) := (hu.add ((MerkleBounds.const 2).mul hh)).add (MerkleBounds.const 1)
  have vw : SigmaSharesCost.P (fun i => branchWidth i.v i.h) := (hv.add ((MerkleBounds.const 2).mul hh)).add (MerkleBounds.const 1)
  have L : SigmaSharesCost.P (fun i => if left then i.u else branchWidth i.u i.h) := by cases left <;> assumption
  have R : SigmaSharesCost.P (fun i => if left then branchWidth i.v i.h else i.v) := by cases left <;> assumption
  obtain ⟨K,d,bound⟩ := SigmaAndHonest.uniform
  exact ((MerkleBounds.const K).mul ((((((((((L.add R).add hh).add ha).add hb).add hj).add hk).add hm).add hn).add (MerkleBounds.const 1)).pow d)).of_le
    fun i => bound {i with u:=if left then i.u else branchWidth i.u i.h,v:=if left then branchWidth i.v i.h else i.v}

theorem firstP (left : Bool) : SigmaSharesCost.P (fun i => (SigmaOrHonest.commit left i.u i.v i.h i.a i.b i.j i.k i.M i.N).bound) := by
  obtain ⟨hu,hv,hh,ha,hb,hj,hk,hm,hn⟩ := SigmaSharesCost.coord
  have t := lens ha hb
  have z := lens hj hk
  have tz := lens t z
  have source : SigmaSharesCost.P (fun i => (coins i.h).bound) :=
    (MerkleBounds.const GGMHM.KM).mul ((((MerkleBounds.const 3).mul hh).add (MerkleBounds.const 2)).pow 2)
  unfold SigmaOrHonest.commit SigmaOrHonest.step
  apply sqStage (sv _ _ _ ?_ ?_ source) (sqStage (sv _ _ _ ?_ ?_ (moved left)) (rt _ _ ?_ ?_))
  all_goals cases left <;> simp only [bytes,width,tuple,SigmaOrHonest.inputArg,SigmaOrHonest.keep,args,firstField,secondField,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ite_true,ite_false,Bool.false_eq_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem replyP (left : Bool) : SigmaSharesCost.P (fun i => (SigmaOrResponse.respond left i.h i.a i.b i.k i.M).bound) := by
  obtain ⟨_,_,hh,ha,hb,_,hk,hm,_⟩ := SigmaSharesCost.coord
  unfold SigmaOrResponse.respond
  apply sqStage (sv _ _ _ ?_ ?_ xorP) (sqStage (sv _ _ _ ?_ ?_ hm) (rt _ _ ?_ ?_))
  all_goals cases left <;> simp only [bytes,width,tuple,SigmaOrResponse.xorInput,SigmaOrResponse.source,SigmaOrResponse.out,args,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ite_true,ite_false,Bool.false_eq_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem uniform : ∃ K d : ℕ, ∀ (i : Inputs) (left : Bool),
    (SigmaOrHonest.commit left i.u i.v i.h i.a i.b i.j i.k i.M i.N).M.cost +
    (SigmaOrResponse.respond left i.h i.a i.b i.k i.M).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  obtain ⟨K,d,h⟩ := ((firstP true).add (replyP true)).add ((firstP false).add (replyP false))
  refine ⟨K,d,fun i l => ?_⟩
  have a := Stage.cost (SigmaOrHonest.commit l i.u i.v i.h i.a i.b i.j i.k i.M i.N)
  have b := Stage.cost (SigmaOrResponse.respond l i.h i.a i.b i.k i.M)
  apply le_trans (Nat.add_le_add a b)
  cases l
  · exact le_trans (Nat.le_add_left _ _) (h i)
  · exact le_trans (Nat.le_add_right _ _) (h i)
end Foundations.SigmaOrProverCost
