import Definitions.Def_Foundations_ThresholdGSFlatVector
import Definitions.Def_Foundations_GQCost

/-! Uniform bounds for the full modular GS response machine. The field
matrix and routing instructions count towards the tape description. -/
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdGSFlatCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open Cslib.Crypto.Protocols.SecretSharing ThresholdGSFlatVector ThresholdGSResponsePort

structure Inputs where
  q : ℕ
  N : ℕ
  m : ℕ
  w : ℕ
  b : ℕ
  [prime : Fact q.Prime]
  p : Shamir.Params (ZMod q) (Fin N)
  L : Finset (Fin N)
  num : Fin m ≃ L
attribute [instance] Inputs.prime

def size (i : Inputs) := i.N+i.m+i.w+i.b
theorem queue_width (i : Inputs) : width (bytes (i.b*i.N::widths i.w i.b i.m)) (i.b*i.N::widths i.w i.b i.m)
    (queue i.p i.L i.b) ≤room i.w i.b i.N := by
  let ks := i.b*i.N::widths i.w i.b i.m
  have each (j : Fin i.N) : width (bytes ks) ks (task i.p i.L i.b j) ≤ bytes [i.w,i.w,i.w,i.b,i.b] := by
    have h := Nat.min_le_left i.b (i.b*i.N-j.val*i.b)
    simp [ks,widths,task,tuple,width,bytes] at *;omega
  have all (js : List (Fin i.N)) : width (bytes ks) ks (tuple (js.map (task i.p i.L i.b)))≤js.length*(2*bytes [i.w,i.w,i.w,i.b,i.b]+1) := by
    induction js with
    | nil => simp [tuple,width]
    | cons j js ih =>
      change (2*width (bytes ks) ks (task i.p i.L i.b j)+1)+_≤(js.length+1)*_
      rw [Nat.add_mul,one_mul,add_comm (js.length*_)]
      exact add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (each j)) 1) ih
  simpa [queue,room,ks] using all (List.finRange i.N)

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(machine i.p i.L i.num i.w i.b).cost≤K*(size i+1)^d := by
  change Poly size _
  have n : Poly size Inputs.N := linear (by intro i;unfold size;omega)
  have m : Poly size Inputs.m := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have f : Poly size (fun i => (ThresholdRSAAuxPort.rsa i.w i.b).bound) := by
    unfold ThresholdRSAAuxPort.rsa ShamirRoot.seq unbox AccumulatorBinding.unboxBound
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have wk : Poly size (fun i => (worker i.w i.b).bound) := by
    apply sqStage (sv _ _ _ ?_ ?_ f) (sqStage (rt _ _ ?_ ?_) f)
    all_goals
      try simp only [bytes, width, widths, firstPow, secondPow, tuple, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have dc : Poly size (fun i => (dots i.b (weights i.p i.L i.num)).bound) := by
    unfold dots PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rc : Poly size (fun i => room i.w i.b i.N) := by
    unfold room
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have pr : Poly size (fun i => (prepare i.p i.L i.num i.w i.b).bound) := by
    apply sqStage (sv _ _ _ ?_ ?_ dc) (rt _ _ ?_ (rc.of_le queue_width))
    all_goals
      try simp only [bytes, width, widths, firstPow, secondPow, tuple, List.sum_cons,
        List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have idc := ((MerkleBounds.const GGMHM.KM).mul (((n.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.N*(2*i.w+1)))
  exact GenericThresholdSig.KeyGenTape.seqCost (pr.of_le (fun _ => Stage.cost _))
    (GenericThresholdSig.BlameTape.map_cost (wk.of_le (fun _ => Stage.cost _)) idc rc n)
end Foundations.ThresholdGSFlatCost
