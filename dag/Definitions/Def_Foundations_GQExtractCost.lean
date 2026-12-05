import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_GQExtract

/-! # Uniform cost of the GQ extractor
The binary widths of the modulus, challenge and public exponent bound the
clock and the description of comparison, division, Bézout and routing stages.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Foundations.GQExtractCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo GQCost MerkleBounds RSAHashWires RSAHashStages ShamirRoot
variable {ι : Type} {z : ι → ℕ}
theorem inv {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (inverse (f i)).bound) := by
  unfold inverse BezoutInverseMachine.bound BezoutInverseMachine.width BezoutInverseMachine.states BezoutInverseMachine.count
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem quot {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (quotient (f i)).bound) := by
  unfold quotient ShamirQuotient.bound ShamirQuotient.width ShamirQuotient.states ShamirQuotient.count
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem ub {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (unbox (f i)).bound) := by
  unfold unbox AccumulatorBinding.unboxBound
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem prod {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (product (f i)).bound) := by
  unfold product ShamirRoot.seq unbox AccumulatorBinding.unboxBound
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem sg {f g : ι → ℕ} (hf : Poly z f) (hg : Poly z g) : Poly z (fun i => (signed (f i) (g i)).bound) := by
  unfold signed AccumulatorSignedPower.bound AccumulatorSignedPower.fullCap BezoutInverseMachine.bound BezoutInverseMachine.width BezoutInverseMachine.states BezoutInverseMachine.count Carry.onFirstFactor
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem df (flag : Bool) {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (RSAHashUnitBranch.diff flag (f i)).bound) := by
  unfold RSAHashUnitBranch.diff RSAHashDifference.bound
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem sw {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (RSAHashStages.swap (f i)).bound) := by
  unfold RSAHashStages.swap
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem pk {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (RSAHashStages.pick (f i)).bound) := by
  unfold RSAHashStages.pick
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem carry {f : ι → ℕ} {a : ι → Stage} (hf : Poly z f) (ha : Poly z (fun i => (a i).bound)) :
    Poly z (fun i => (first (f i) (a i)).bound) :=
  (((MerkleBounds.const 4).mul hf).add (MerkleBounds.const 15921400)).mul ha

theorem root {f g : ι → ℕ} (hf : Poly z f) (hg : Poly z g) :
    Poly z (fun i => (ShamirRoot.algorithm (f i) (g i)).bound) := by
  have hcap : Poly z (fun i => ShamirRoutes.budget (f i) (g i)) := (MerkleBounds.const 240).mul ((hf.add hg).add (MerkleBounds.const 1))
  have hr := (MerkleBounds.const GGMHM.KM).mul ((((MerkleBounds.const 200).mul hcap).add (MerkleBounds.const 200)).pow 2)
  have hk : Poly z (fun i => ShamirQuotient.K (2*g i+1)) :=
    ((MerkleBounds.const 2).mul (((MerkleBounds.const 2).mul hg).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)
  unfold ShamirRoot.algorithm inverseStep productStep divideStep powerStep
  apply sqStage (sqStage hr (carry hcap (inv hg)))
  apply sqStage (sqStage hr (carry hcap (prod hg)))
  apply sqStage (sqStage hr (carry hcap (quot hg)))
  apply sqStage (sqStage hr (carry hcap (signed_bound hf hg)))
  exact sqStage hr (sg hf hk)

theorem branchP {f : ι → ℕ} {a b : ι → Stage} (hf : Poly z f) (ha : Poly z (fun i => (a i).bound))
    (hb : Poly z (fun i => (b i).bound)) : Poly z (fun i => (branch (f i) (a i) (b i)).bound) := by
  have hm := (MerkleBounds.const 4).mul (((hf.add ha).add hb).add (MerkleBounds.const 2))
  have hw : Poly z (fun i => width (f i) [] (tuple [.input,.input])) := by
    change Poly z (fun i => (2*f i+1)+((2*f i+1)+0))
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  unfold branch
  exact sqStage (wire hf hw) (sqStage (carry hm ha) (sqStage (sw hm) (sqStage (carry hm hb) (pk hm))))

def size (i : ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2.size
abbrev P := Poly size
theorem coords : P Prod.fst ∧ P (fun i => i.2.1) ∧ P (fun i => i.2.2.size) := by
  refine ⟨?_,?_,?_⟩
  all_goals apply linear;intro i;unfold size;omega

theorem orderedP : P (fun i => (RSAHashUnitBranch.ordered i.1 i.2.1 i.2.2).bound) := by
  obtain ⟨hw,hb,he⟩ := coords
  unfold RSAHashUnitBranch.ordered
  apply sqStage (sv _ _ _ ?_ ?_ (df false hb)) (sqStage (sv _ _ _ ?_ ?_ (signed_bound hw (MerkleBounds.const 1)))
    (sqStage (rt _ _ ?_ ?_) (sqStage (root hw (hb.add he)) (ub hw))))
  all_goals simp only [bytes,width,tuple,GQExtract.arg,RSAHashUnitBranch.sizes,RSAHashUnitBranch.ratioArg,RSAHashUnitBranch.rootArg,RSAHashSort.perm,RSAHashFactorBranch.sizes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits,List.length_replicate,ite_true,Bool.false_eq_true,ite_false]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem sortP : P (fun i => (RSAHashSort.algorithm i.1 i.2.1 i.2.2).bound) := by
  obtain ⟨hw,hb,he⟩ := coords
  unfold RSAHashSort.algorithm
  apply sqStage (sv _ _ _ ?_ ?_ (df true hb)) (sqStage (branchP ?_ (rt _ _ ?_ ?_) (rt _ _ ?_ ?_)) orderedP)
  all_goals simp only [bytes,width,tuple,GQExtract.arg,RSAHashUnitBranch.sizes,RSAHashUnitBranch.ratioArg,RSAHashUnitBranch.rootArg,RSAHashSort.perm,RSAHashFactorBranch.sizes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits,List.length_replicate,ite_true,Bool.false_eq_true,ite_false]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul

theorem uniform : ∃ K d : ℕ, ∀ w B e, (GQExtract.extractor w B e).M.cost ≤ K*(w+B+e.size+1)^d := by
  have h : P (fun i => (GQExtract.extractor i.1 i.2.1 i.2.2).bound) := by
    obtain ⟨hw,hb,he⟩ := coords
    unfold GQExtract.extractor
    apply sqStage (rt _ _ ?_ ?_) sortP
    all_goals simp only [bytes,width,tuple,GQExtract.arg,RSAHashUnitBranch.sizes,RSAHashUnitBranch.ratioArg,RSAHashUnitBranch.rootArg,RSAHashSort.perm,RSAHashFactorBranch.sizes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits,List.length_replicate,ite_true,Bool.false_eq_true,ite_false]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,h⟩ := h
  exact ⟨K,d,fun w B e => (Stage.cost _).trans (h (w,B,e))⟩
end Foundations.GQExtractCost
