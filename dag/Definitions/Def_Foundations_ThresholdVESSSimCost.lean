import Definitions.Def_Foundations_ThresholdVESSSimBatch

/-! Uniform whole-tape cost of the VESS simulation arithmetic. The bound
covers all fair coins, scalar challenge splits, double powers and serialization. -/
set_option maxHeartbeats 2200000
namespace Foundations.ThresholdVESSSimCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatVector ThresholdVESSSimBatch PrimeShamirWords PrimeShamirTapeSchemes
structure Inputs where
  q : ℕ
  P : ℕ
  n : ℕ
  m : ℕ
  k : ℕ
  w : ℕ
  b : ℕ
  t : ℕ
  [prime : Fact q.Prime]
  fs : Fin m → Form q k
  pos : Fin n → Fin m
  neg : Fin n → Fin m
attribute [instance] Inputs.prime

def size (i : Inputs) := i.n+i.m+i.k+i.w+i.b+i.t

theorem routing (i : Inputs) : width (bytes (ThresholdVESSSimBatch.widths i.w i.b i.n i.m))
    (ThresholdVESSSimBatch.widths i.w i.b i.n i.m) (ThresholdVESSSimBatch.queue i.P i.w i.b i.pos i.neg)≤room i.w i.b i.n := by
  let ks := ThresholdVESSSimBatch.widths i.w i.b i.n i.m
  have each (j : Fin i.n) : width (bytes ks) ks (job i.P i.w i.b i.pos i.neg j)≤bytes [i.w,i.w,i.w,i.b,i.b] := by
    simp [ks,job,ThresholdVESSSimBatch.widths,tuple,width,bytes,ThresholdVESSBoardTape.read];omega
  have all (js : List (Fin i.n)) : width (bytes ks) ks (tuple (js.map (job i.P i.w i.b i.pos i.neg)))≤js.length*(2*bytes [i.w,i.w,i.w,i.b,i.b]+1) := by
    induction js with
    | nil => simp [tuple,width]
    | cons j js ih =>
      change (2*width (bytes ks) ks (job i.P i.w i.b i.pos i.neg j)+1)+_≤(js.length+1)*_
      rw [Nat.add_mul,one_mul,add_comm (js.length*_)]
      exact add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (each j)) 1) ih
  simpa [ThresholdVESSSimBatch.queue,List.ofFn_eq_map,room] using all (List.finRange i.n)

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(tape i.P i.w i.b i.t i.fs i.pos i.neg).cost≤K*(size i+1)^d := by
  change Poly size _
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
  have sh : Poly size (fun i => (sharing i.b i.t i.fs).cost) := by
    have cap : Poly size (fun i => 1000000000000000000*(i.b+PrimeShamirTape.work i.b
        (i.b+i.t*i.k) i.m (i.t*i.k)+10)^3) := by
      unfold PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
    exact cap.of_le (fun i => sharing_cost i.b i.t i.fs)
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
  apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdDec.UniformCost.carry sh ?_) (fin.of_le (fun _ => Stage.cost _))
  simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

end Foundations.ThresholdVESSSimCost
