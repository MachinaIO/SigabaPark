import Definitions.Def_Foundations_ThresholdSpanPackedAffine
import Definitions.Def_Foundations_ThresholdVESSLinearCost

/-! Uniform clock and description bounds for runtime vector arithmetic.
The shared multiply-add worker has cost independent of the vector length. -/
namespace Foundations.ThresholdSpanAffineCost
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open RSAHashWires RSAHashStages ShamirRoot MerkleBounds GQCost ThresholdSpanPackedAffine
noncomputable def cellCap (b : ℕ) := DHM.clockOf (3*b) (ParallelLiveOffset.pre b) 1 +
  846*3^34*(60*ParallelLiveOffset.pre b+12445+64)^2
theorem cell (b q : ℕ) : (ParallelLiveOffset.machine b q (3*b)).cost≤cellCap b := by
  rw [ParallelLiveOffset.machine,DHM.cost_mach]
  apply Nat.add_le_add_left
  apply DHM.descLen_le
  have h := DHM.size_le_of_loopFree (p := DHM.coinsP 2 11 0 ⨾ ParallelLiveOffset.setup b q)
    ⟨DHM.lf_coinsP ..,(ParallelLiveOffset.shape b q).lf_setup⟩
  have hc := (ParallelLiveOffset.shape b q).pc_pre
  simp only [pcount,DHM.pcount_coinsP] at h
  simp only [DHM.mprog,Prog.size,ParallelOffsetMachine.post,Prim.pad,ParallelOffsetMachine.core,size_map,(ParallelOffsetTape.bounds 0).2]
  simp only [Prog.size] at h
  omega
theorem catBound (N : ℕ) (ks : List ℕ) (xs : List Expr) (b : ℕ) (h : ∀ e∈xs,width N ks e≤b) :
    width N ks (catAll xs)≤xs.length*b := by
  induction xs with
  | nil => simp [catAll,width]
  | cons a xs ih =>
    simpa [catAll,width,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))
theorem vector {ι : Type} {S q b n : ι → ℕ} (hb : Poly S b) (hn : Poly S n) :
    Poly S (fun i => (ThresholdSpanPackedAffine.machine (q i) (b i) (n i)).cost) := by
  have wk : Poly S (fun i => (ParallelLiveOffset.machine (b i) (q i) (3*b i)).cost) := by
    apply Poly.of_le (g:=fun i => cellCap (b i)) _ (fun i => cell _ _)
    unfold cellCap DHM.clockOf ParallelLiveOffset.pre
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  have nb : Poly S (fun i => n i*(2*(3*b i)+1)) := hn.mul (((MerkleBounds.const 2).mul ((MerkleBounds.const 3).mul hb)).add (MerkleBounds.const 1))
  have prep := rt (z:=S) (fun i => [b i*n i,b i*n i,b i*n i]) (fun i => tuple (List.ofFn (job (n:=n i) (b i)))) (by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul) (nb.of_le (by
      intro i
      apply (ThresholdVESSLinearCost.tuple_bound _ _ _ (3*b i) ?_).trans_eq (by simp)
      intro z hz;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      simp only [job,ThresholdSpanMatrixPass.get,width];omega))
  have join := rt (z:=S) (fun i => List.replicate (n i) (b i)) (fun i => catAll (List.ofFn (fun j : Fin (n i) => .reg j.val))) (by
    simp [bytes]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul) ((hn.mul hb).of_le (by
      intro i
      apply (catBound _ _ _ (b i) ?_).trans_eq (by simp)
      intro z hz;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      have jl : j.val < (List.replicate (n i) (b i)).length := by simpa using j.isLt
      simp [width,List.getElem?_eq_getElem jl]))
  exact GenericThresholdSig.KeyGenTape.seqCost (prep.of_le (fun _ => Stage.cost _))
    (GenericThresholdSig.BlameTape.map_cost wk (join.of_le (fun _ => Stage.cost _)) nb hn)
theorem dot {ι : Type} {S q b n : ι → ℕ} [∀ i,Fact (q i).Prime] (hb : Poly S b) (hn : Poly S n) :
    Poly S (fun i => (ThresholdSpanPackedAffine.dot (q i) (b i) (n i)).cost) := by
  apply GenericThresholdSig.KeyGenTape.seqCost (vector hb hn)
  apply Poly.of_le _ (fun _ => Stage.cost _)
  unfold ThresholdGSFlatVector.dots PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
end Foundations.ThresholdSpanAffineCost
