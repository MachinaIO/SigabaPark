import Definitions.Def_Foundations_ThresholdSpanFixedLoop
import Definitions.Def_Foundations_ThresholdSpanBufferCost
/-! The solver pays for two microsteps in each pass through one loop body.
The loop construction charges its body clock once per iteration. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdSpanFixedCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires GQCost ThresholdSpanBufferCost
open ThresholdSpanBufferTape ThresholdSpanScheduledTape ThresholdSpanFixedLoop
local macro "poly_fit" : tactic => `(tactic| with_reducible repeat' first | assumption | exact rowP | exact wP | exact mP | exact nP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem wordP : P (fun i => sizeWord i.q i.m i.n) := by
  simp only [sizeWord,ThresholdSpanScheduledTape.sizes,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  poly_fit
theorem fwP : P (fun i => (fw i.q i.m i.n).bound) := by
  apply sqStage (sv _ _ _ ?_ ?_ forwardP) (rt _ _ ?_ ?_)
  all_goals
    simp only [ThresholdSpanScheduledTape.sizes,fSizes,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    poly_fit
theorem bwP : P (fun i => (bw i.q i.m i.n).bound) := by
  apply sqStage (sv _ _ _ ?_ ?_ backwardP) (rt _ _ ?_ ?_)
  all_goals
    simp only [ThresholdSpanScheduledTape.sizes,bSizes,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    poly_fit
open Yao.PrepWriter Cascade.PacketRoute in
theorem prepP : P (fun i => (prepare i.q i.m i.n).bound) := by
  have h := wordP
  simp only [prepare,Cascade.PacketRoute.route,Yao.PrepWriter.tuple,cat,framed,test,lit,slice,field,List.length_cons,List.length_nil]
  poly_fit
open Yao.PrepWriter Cascade.PacketRoute in
theorem swapP {g : Inputs → ℕ} (hg : P g) : P (fun i => (ThresholdSpanScheduledTape.swap (g i)).bound) := by
  simp only [ThresholdSpanScheduledTape.swap,Cascade.PacketRoute.route,Yao.PrepWriter.tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]
  poly_fit
open Yao.PrepWriter Cascade.PacketRoute in
theorem branchP {g : Inputs → ℕ} (hg : P g) : P (fun i => (Cascade.PacketBranch.stage (g i) (fw i.q i.m i.n) (bw i.q i.m i.n)).bound) := by
  let b := fun i => 4*(g i+(fw i.q i.m i.n).bound+(bw i.q i.m i.n).bound+2)
  have hb : P b := (MerkleBounds.const 4).mul (((hg.add fwP).add bwP).add (MerkleBounds.const 2))
  apply sqStage (GQExtractCost.carry hb fwP) (sqStage ?_ (sqStage (GQExtractCost.carry hb bwP) ?_))
  all_goals
    simp only [Cascade.PacketBranch.swap,Cascade.PacketBranch.pick,Cascade.PacketRoute.route,Yao.PrepWriter.tuple,cat,framed,blank,lit,field,slice,List.length_cons,List.length_nil]
    poly_fit
theorem microP : P (fun i => (micro i.q i.m i.n).bound) :=
  sqStage prepP (sqStage (GQExtractCost.carry prepP (branchP prepP)) (swapP (GQExtractCost.carry prepP (branchP prepP))))
theorem loopP : P (fun i => (loop i.q i.m i.n).cost) := by
  have hb := (sqStage microP microP).of_le (fun i => (body i.q i.m i.n).cost)
  obtain ⟨c,k,h⟩ := BLSAggregateRepeat.uniform
  exact ((MerkleBounds.const c).mul ((((hb.add wordP).add (mP.add (MerkleBounds.const 1))).add (MerkleBounds.const 1)).pow k)).of_le
    (fun i => h (body i.q i.m i.n).M (sizeWord i.q i.m i.n) (i.m+1))
theorem initP : P (fun i => (initial i.q i.m i.n).bound) := by
  apply rt _ _ ?_ ?_
  all_goals
    simp only [ThresholdSpanPackedRows.dims,ThresholdSpanPackedRows.data,ThresholdSpanSolverStep.zeros,timer,
      List.length_append,List.length_replicate,PrimeShamirTapeSchemes.pack_length,tuple,width,bytes,List.sum_cons,
      List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some,Nat.sub_self,Nat.add_zero]
    have h := cellsP
    poly_fit
theorem finalP : P (fun i => (finalStage i.q i.m i.n).bound) := by
  apply sqStage (rt _ _ ?_ ?_) (sqStage (rt _ _ ?_ ?_) (rt _ _ ?_ ?_))
  all_goals
    simp only [ThresholdSpanScheduledTape.sizes,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    have h := wordP
    poly_fit
theorem succP : P (fun i => (ThresholdSpanFixedLoop.machine i.q i.n (i.m+1)).M.cost) :=
  (sqStage initP (sqStage loopP finalP)).of_le fun i => (ThresholdSpanFixedLoop.machine i.q i.n (i.m+1)).cost
theorem zeroP : P (fun i => (ThresholdSpanFixedLoop.machine i.q i.n 0).M.cost) := by
  have hb : P (fun i => (ThresholdSpanSolverStep.constant i.q 0 i.n true).bound) := by
    apply rt _ _ ?_ ?_
    all_goals
      simp only [ThresholdSpanPackedRows.dims,ThresholdSpanPackedRows.cells,ThresholdSpanSolverStep.zeros,PrimeShamirTapeSchemes.pack_length,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.zero_mul,Nat.mul_zero]
      poly_fit
  exact hb.of_le fun i => (ThresholdSpanSolverStep.constant i.q 0 i.n true).cost
theorem uniform : ∃ c k : ℕ, ∀ q [Fact q.Prime] d m,
    (ThresholdSpanFixedLoop.machine q d m).M.cost≤c*(m+d+q.size+1)^k := by
  obtain ⟨A,e,h⟩ := succP
  obtain ⟨B,f,h'⟩ := zeroP
  refine ⟨A+B,max e f,?_⟩
  intro q inst d m
  cases m with
  | zero =>
    apply (h' ⟨q,0,d⟩).trans
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))
  | succ m =>
    apply (h ⟨q,m,d⟩).trans
    apply Nat.mul_le_mul (by omega)
    change (m+d+q.size+1)^e ≤ (m+1+d+q.size+1)^_
    apply (Nat.pow_le_pow_left (show m+d+q.size+1 ≤ m+1+d+q.size+1 by omega) e).trans
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)
end Foundations.ThresholdSpanFixedCost
