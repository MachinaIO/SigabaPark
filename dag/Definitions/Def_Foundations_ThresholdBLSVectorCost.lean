import Definitions.Def_Foundations_ThresholdBLSVectors
import Definitions.Def_Foundations_GQCost

/-! Uniform routing and map-loop costs for any number of encoded G1 or G2 rows. -/
namespace Foundations.ThresholdBLSVectorCost
open SigabaNeo RSAHashWires RSAHashStages ShamirRoot MerkleBounds ThresholdBLSRowBatch
open Pairing ThresholdBLSRowTape
structure Inputs where
  p : Certified.Params
  n : ℕ
  w : ℕ
  worker : Machine
def size (i : Inputs) := k i.p+i.n+i.w+i.worker.cost

theorem queue_width (i : Inputs) :
    width (bytes (layout i.p i.n i.w)) (layout i.p i.n i.w) (queue i.p i.n)≤room i.p i.n i.w := by
  let ks := layout i.p i.n i.w
  have each (j : Fin i.n) : width (bytes ks) ks (job i.p i.n j)≤bytes (slots (k i.p) i.w) := by
    have h := Nat.min_le_left (k i.p) (k i.p*i.n-j.val*k i.p)
    simp [ks,layout,job,slice,tuple,width,bytes,slots] at *;omega
  have all (js : List (Fin i.n)) : width (bytes ks) ks (tuple (js.map (job i.p i.n)))≤js.length*(2*bytes (slots (k i.p) i.w)+1) := by
    induction js with
    | nil => simp [tuple,width]
    | cons j js ih =>
      change (2*width (bytes ks) ks (job i.p i.n j)+1)+_≤(js.length+1)*_
      rw [Nat.add_mul,one_mul,add_comm (js.length*_)]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (each j)) 1) ih
  simpa [queue,room,ks] using all (List.finRange i.n)

theorem uniform : ∃ C d : ℕ,∀ i : Inputs,(batch i.p i.n i.w i.worker).cost≤C*(size i+1)^d := by
  change Poly size _
  have hn : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have hw : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have hk : Poly size (fun i => k i.p) := linear (by intro i;unfold size;omega)
  have hs : Poly size (fun i => i.worker.cost) := linear (by intro i;unfold size;omega)
  have hr : Poly size (fun i => room i.p i.n i.w) := by
    simp only [room,slots,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  have routeCost := GQCost.rt (fun i : Inputs => layout i.p i.n i.w) (fun i => queue i.p i.n) (by
    simp only [layout,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add) (hr.of_le queue_width)
  have post := ((MerkleBounds.const GGMHM.KM).mul (((hn.mul (((MerkleBounds.const 2).mul hw).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.n*(2*i.w+1)))
  exact GenericThresholdSig.KeyGenTape.seqCost (routeCost.of_le (fun _ => Stage.cost _))
    (GenericThresholdSig.BlameTape.map_cost hs post hr hn)

end Foundations.ThresholdBLSVectorCost
