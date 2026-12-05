import Definitions.Def_Foundations_ThresholdVESSEndpointArithmetic
import Definitions.Def_Foundations_ThresholdVESSEndpointRoutesCost

/-! Polynomial cost of the deterministic verifier replay and response check,
and the honest prover's scalar updates and group replay. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires MerkleBounds ShamirRoot GQCost
open ThresholdVESSSimSchedule
theorem projection_width (N d b L : ℕ) (ks : List ℕ) :
    width L ks (ThresholdVESSCheckTape.projection N d b)≤count (Coin N d)*b := by
  apply (ThresholdVESSLinearCost.cat_bound _ _ _ b ?_).trans_eq (by simp)
  intro e he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  exact Nat.min_le_left .. 
theorem projectionP (L : Inputs → ℕ) (ks : Inputs → List ℕ) :
    P (fun i => width (L i) (ks i) (ThresholdVESSCheckTape.projection i.N i.d i.b)) :=
  (coinP.mul bP).of_le (fun i => projection_width ..)
theorem checkP : P (fun i => (ThresholdVESSBoardCheck.check i.P i.k i.d i.w i.b i.x).cost) := by
  let ks := fun (i : Inputs) => ThresholdVESSBoardCheck.dataSizes i.N i.d i.w i.b++ThresholdVESSBoardCheck.frameSizes i.N i.d i.w i.b
  let L := fun (i : Inputs) => bytes (ThresholdVESSBoardCheck.frameSizes i.N i.d i.w i.b)
  have lp : P L := by simp only [L,bytes,ThresholdVESSBoardCheck.frameSizes,ThresholdVESSBoardCheck.baseSize,ThresholdVESSBoardCheck.dataSizes,ThresholdVESSRawWires.rawWidths,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some];with_reducible repeat' first | assumption | apply projectionP | exact coinP | exact slotP | exact coordP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have proj : P (fun i => width (bytes (ks i)) (ks i) (ThresholdVESSCheckTape.projection i.N i.d i.b)) :=
    (coinP.mul bP).of_le (fun i => projection_width ..)
  have test : P (fun i => (ThresholdVESSCheckTape.machine i.q i.P i.N i.d i.w i.b (ks i) (L i)).cost) := by
    apply useBound
    apply sqStage (sv _ _ _ ?_ ?_ replayP) (sqStage (rt _ _ ?_ ?_) (eqF L lp))
    all_goals
      try simp only [ThresholdVESSCheckTape.request,ThresholdVESSCheckTape.rawExpr,tuple,width,bytes,ThresholdVESSBoardCheck.frameSizes,ThresholdVESSBoardCheck.baseSize,ThresholdVESSBoardCheck.dataSizes,ThresholdVESSRawWires.rawWidths,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ks,L]
      with_reducible repeat' first | assumption | apply projectionP | exact coinP | exact slotP | exact coordP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  apply GenericThresholdSig.KeyGenTape.seqCost (useBound (sqStage (GQExtractCost.carry ?_ prepP) (rt _ _ ?_ ?_))) test
  all_goals
    try simp only [tuple,width,bytes,ThresholdVESSBoardCheck.frameSizes,ThresholdVESSBoardCheck.baseSize,ThresholdVESSBoardCheck.dataSizes,ThresholdVESSRawWires.rawWidths,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    with_reducible repeat' first | assumption | apply projectionP | exact coinP | exact slotP | exact coordP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem collect_width (N d b : ℕ) (ks : List ℕ) (L : ℕ)
    (hc : ks[0]?.getD 0=b) (hs : ks[1]?.getD 0=b*count (Coin N d)) :
    width L ks (ThresholdVESSAdvanceTape.collect N d b)≤6*(count (Coin N d)*b)+3 := by
  let m := count (Coin N d)
  have a := ThresholdVESSLinearCost.cat_bound L ks (List.replicate m (.reg 0)) b (by
    intro e he;have eq := List.eq_of_mem_replicate he;subst e;simpa [width,hc])
  have y := ThresholdVESSLinearCost.cat_bound L ks (List.ofFn fun i : Fin m => ThresholdSpanMatrixPass.get b 3 (ThresholdVESSCheckTape.position (N:=N) (d:=d) i)) b (by
    intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he;exact Nat.min_le_left ..)
  simp only [List.length_ofFn,List.length_replicate] at a y
  unfold ThresholdVESSAdvanceTape.collect
  simp only [tuple,width,hs,List.length_nil,ThresholdVESSAdvanceTape.scalarCount]
  dsimp only [m] at a y
  rw [Nat.mul_comm b]
  omega
theorem advanceP : P (fun i => (ThresholdVESSAdvanceTape.machine i.q i.P i.N i.d i.w i.b).cost) := by
  let ks (i : Inputs) := i.b::i.b*count (Coin i.N i.d)::ThresholdVESSBoardCheck.frameSizes i.N i.d i.w i.b
  have coll : P (fun i => width (bytes (ks i)) (ks i) (ThresholdVESSAdvanceTape.collect i.N i.d i.b)) :=
    ((((const 6).mul (coinP.mul bP))).add (const 3)).of_le (fun i => collect_width i.N i.d i.b (ks i) (bytes (ks i)) rfl rfl)
  apply GenericThresholdSig.KeyGenTape.seqCost (useBound (sqStage (rt _ _ ?_ ?_) (sqStage
    (sv _ _ _ ?_ coll (ThresholdSpanAffineCost.vector (q:=fun i => i.q) bP coinP)) (rt _ _ ?_ ?_)))) replayP
  all_goals
    try simp only [tuple,width,bytes,ThresholdVESSBoardCheck.frameSizes,ThresholdVESSBoardCheck.baseSize,ThresholdVESSBoardCheck.dataSizes,ThresholdVESSRawWires.rawWidths,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ThresholdVESSAdvanceTape.scalarCount,ks]
    with_reducible repeat' first | assumption | apply projectionP | exact coinP | exact slotP | exact coordP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.ThresholdVESSEndpointCost
