import Definitions.Def_Foundations_ThresholdVESSEndpointCost

/-! Resource bounds for native board preparation and modular transcript replay.
The scalar matrix and the group-operation queue are both counted. -/
set_option maxHeartbeats 2400000
namespace Foundations.ThresholdVESSEndpointArithmetic
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds
open GQCost (sqStage sv rt)
open ThresholdVESSSimSchedule ThresholdVESSNormalize ThresholdVESSRawWires ThresholdVESSFullTape
open ThresholdVESSFullCost
theorem prep : Poly ThresholdVESSFullCost.size (fun i => (preprocess i.P i.k i.d i.w i.b i.x).bound) := by
  have n : Poly size Inputs.N := linear (by intro i;unfold size;omega)
  have nd : Poly size (fun i => i.N*i.d) := linear (by intro i;unfold size;omega)
  have k : Poly size Inputs.k := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have t : Poly size Inputs.t := linear (by intro i;unfold size;omega)
  have src : Poly size sourceN := by
    unfold sourceN Source count ThresholdVESSBoardTape.Job
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,←Nat.mul_assoc]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have co : Poly size coordN := by
    unfold coordN Coord Branch Bit count
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have tgt : Poly size targetN := by
    unfold targetN Target count;rw [show (fun i : Inputs => Fintype.card (Bool × Coord i.N i.d))=fun i => 2*coordN i by funext i;simp [coordN,count]]
    exact (MerkleBounds.const 2).mul co
  let Z := fun i : Inputs => (⟨i.q,i.P,targetN i,sourceN i,i.w,i.b,form (d:=i.d) (k:=i.k) i.x⟩ : ThresholdVESSLinearCost.Inputs)
  have zsize : Poly size (ThresholdVESSLinearCost.size ∘ Z) := ((tgt.add src).add w).add b
  obtain ⟨K,a,h⟩ := ThresholdVESSLinearCost.uniform
  have matrix : Poly size (fun i => (ThresholdVESSLinearTape.machine i.P i.w i.b (form (d:=i.d) (k:=i.k) i.x)).cost) :=
    ((MerkleBounds.const K).mul ((zsize.add (MerkleBounds.const 1)).pow a)).of_le (fun i => h (Z i))
  have raw : Poly size (fun i => bytes (rawWidths i.N i.k i.d i.w i.b)) := by
    simp only [rawWidths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,←Nat.mul_assoc]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have prefixP : Poly size (fun i => (preprocess i.P i.k i.d i.w i.b i.x).bound) := by
    apply sqStage (sv _ _ _ raw ?_ matrix) (rt _ _ ?_ ?_)
    · exact (((MerkleBounds.const 2).mul (src.mul w)).add (MerkleBounds.const 1)).of_le width_collect
    · have e (ks : List ℕ) (v : ℕ) : bytes (v::ks)=2*v+1+bytes ks := by simp [bytes];omega
      simp only [e,countWords]
      change Poly size (fun i => 2*(targetN i*(2*i.w+1))+1+bytes (rawWidths i.N i.k i.d i.w i.b))
      exact ((((MerkleBounds.const 2).mul (tgt.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1)))).add (MerkleBounds.const 1)).add raw)
    · apply Poly.of_le _ width_delivery
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact prefixP
end Foundations.ThresholdVESSEndpointArithmetic

namespace Foundations.ThresholdVESSFinishArithmetic
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds
open GQCost (sqStage sv rt)
open ThresholdGSFlatVector ThresholdVESSSimBatch PrimeShamirWords PrimeShamirTapeSchemes ThresholdVESSSimCost
theorem finishP : Poly ThresholdVESSSimCost.size (fun i => (finish i.P i.w i.b i.pos i.neg).bound) := by
  have n : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have m : Poly size Inputs.m := linear (by intro i;unfold size;omega)
  have k : Poly size Inputs.k := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have t : Poly size Inputs.t := linear (by intro i;unfold size;omega)
  have f : Poly size (fun i => (ThresholdRSAAuxPort.rsa i.w i.b).bound) := by
    unfold ThresholdRSAAuxPort.rsa ShamirRoot.seq unbox AccumulatorBinding.unboxBound
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have wk : Poly size (fun i => (worker i.w i.b).bound) := by
    apply sqStage (sv _ _ _ ?_ ?_ f) (sqStage (rt _ _ ?_ ?_) f)
    all_goals
      try simp only [bytes, width, firstPow, secondPow, tuple, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rc : Poly size (fun i => room i.w i.b i.n) := by
    unfold room
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have idc := ((MerkleBounds.const GGMHM.KM).mul (((n.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.n*(2*i.w+1)))
  have work := GenericThresholdSig.BlameTape.map_cost (wk.of_le (fun _ => Stage.cost _)) idc rc n
  have fin : Poly size (fun i => (finish i.P i.w i.b i.pos i.neg).bound) := by
    apply sv _ _ _ ?_ (rc.of_le routing) work
    simp only [ThresholdVESSSimBatch.widths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact fin
end Foundations.ThresholdVESSFinishArithmetic

namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires MerkleBounds ShamirRoot GQCost
open ThresholdVESSSimSchedule
theorem prepP : P (fun i => (ThresholdVESSFullTape.preprocess i.P i.k i.d i.w i.b i.x).bound) := by
  obtain ⟨K,e,h⟩ := ThresholdVESSEndpointArithmetic.prep
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => h i.toInputs)
  unfold ThresholdVESSFullCost.size
  with_reducible repeat' first | assumption | exact coinP | exact coordP | exact slotP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem finishP : P (fun i => (ThresholdVESSSimBatch.finish i.P i.w i.b (posAt (N:=i.N) (d:=i.d)) negAt).bound) := by
  let arg (i : Inputs) : ThresholdVESSSimCost.Inputs :=
    ⟨i.q,i.P,count (Coord i.N i.d),count (Slot i.N i.d),count (Coin i.N i.d),i.w,i.b,i.t,formAt,posAt,negAt⟩
  obtain ⟨K,e,h⟩ := ThresholdVESSFinishArithmetic.finishP
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => h (arg i))
  simp only [ThresholdVESSSimCost.size,arg]
  with_reducible repeat' first | assumption | exact coinP | exact coordP | exact slotP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem replayP : P (fun i => (ThresholdVESSReplayTape.replay i.q i.P i.N i.d i.w i.b).cost) := by
  apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdDec.UniformCost.carry ?_ ?_) (useBound finishP)
  · apply Poly.of_le (z:=size) _ (fun (i : Inputs) => ThresholdVESSResponseTape.cost i.b (List.ofFn (formAt (q:=i.q) (N:=i.N) (d:=i.d))))
    simp only [List.length_ofFn,PrimeShamirTape.work,PrimeShamirTape.lineCost,SubsetSumVerifyTape.scanCount]
    with_reducible repeat' first | assumption | exact coinP | exact coordP | exact slotP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  · simp only [ThresholdVESSReplayTape.widths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact coinP | exact coordP | exact slotP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.ThresholdVESSEndpointCost
