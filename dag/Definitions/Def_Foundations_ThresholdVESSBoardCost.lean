import Definitions.Def_Foundations_ThresholdVESSBoardTape
import Definitions.Def_Foundations_ThresholdGSFlatCost

/-! Uniform cost of the entire VESS dealer board tape, including every
encrypted binary digit and coefficient commitment. -/
set_option maxHeartbeats 2500000
namespace Foundations.ThresholdVESSBoardCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatVector ThresholdVESSBoardTape
structure Inputs where
  q : ℕ
  P : ℕ
  N : ℕ
  k : ℕ
  w : ℕ
  b : ℕ
  [prime : Fact q.Prime]
  x : Fin N → ZMod q
attribute [instance] Inputs.prime

def size (i : Inputs) := i.N+i.k+i.w+i.b

theorem roster_length (k N b : ℕ) : (roster k N b).length=k+N*(b*2) := by
  simp [roster,List.length_flatMap,List.map_const',Nat.mul_comm]

theorem routing (i : Inputs) :
    let ks := i.b*i.N::widths i.N i.k i.w i.b
    width (bytes ks) ks (tuple ((roster i.k i.N i.b).map (source i.P i.w i.b)))≤
      room i.w i.b (roster i.k i.N i.b).length := by
  let ks := i.b*i.N::widths i.N i.k i.w i.b
  have each (j : Job i.k i.N i.b) : width (bytes ks) ks (source i.P i.w i.b j) ≤ bytes [i.w,i.w,i.w,i.b,i.b] := by
    cases j with
    | inl a => simp [ks,source,widths,tuple,width,bytes,ThresholdVESSBoardTape.read];omega
    | inr z =>
      rcases z with ⟨r,j,z⟩
      have pos : 0 < i.b := Nat.zero_lt_of_lt j.isLt
      cases z <;> simp [ks,source,widths,tuple,width,bytes,ThresholdVESSBoardTape.read,packedBit] <;> omega
  have all (js : List (Job i.k i.N i.b)) : width (bytes ks) ks (tuple (js.map (source i.P i.w i.b)))≤js.length*(2*bytes [i.w,i.w,i.w,i.b,i.b]+1) := by
    induction js with
    | nil => simp [tuple,width]
    | cons j js ih =>
      change (2*width (bytes ks) ks (source i.P i.w i.b j)+1)+_≤(js.length+1)*_
      rw [Nat.add_mul,one_mul,add_comm (js.length*_)]
      exact add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (each j)) 1) ih
  exact all (roster i.k i.N i.b)

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(tape i.x i.k i.P i.w i.b).cost≤K*(size i+1)^d := by
  change Poly size _
  have n : Poly size Inputs.N := linear (by intro i;unfold size;omega)
  have m : Poly size Inputs.k := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have j : Poly size (fun i => (roster i.k i.N i.b).length) := by
    simp only [roster_length]
    exact m.add (n.mul (b.mul (MerkleBounds.const 2)))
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
  have dc : Poly size (fun i => (dots i.b (fun (v : Fin i.N) (j : Fin i.k) => i.x v ^ j.val)).bound) := by
    unfold dots PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rc : Poly size (fun i => room i.w i.b (roster i.k i.N i.b).length) := by
    unfold room
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let prepare := fun i : Inputs => ShamirRoot.seq (save (widths i.N i.k i.w i.b) (.reg 1)
    (dots i.b (fun (v : Fin i.N) (j : Fin i.k) => i.x v ^ j.val)))
    (route (i.b*i.N::widths i.N i.k i.w i.b) (tuple ((roster i.k i.N i.b).map (source i.P i.w i.b))))
  have pr : Poly size (fun i => (prepare i).bound) := by
    apply sqStage (sv _ _ _ ?_ ?_ dc) (rt _ _ ?_ (rc.of_le routing))
    all_goals
      simp only [bytes,width,widths,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have idc := ((MerkleBounds.const GGMHM.KM).mul (((j.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le ((roster i.k i.N i.b).length*(2*i.w+1)))
  exact GenericThresholdSig.KeyGenTape.seqCost (pr.of_le (fun _ => Stage.cost _))
    (GenericThresholdSig.BlameTape.map_cost (wk.of_le (fun _ => Stage.cost _)) idc rc j)
end Foundations.ThresholdVESSBoardCost
