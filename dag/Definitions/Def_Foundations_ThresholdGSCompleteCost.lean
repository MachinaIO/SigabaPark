import Definitions.Def_Foundations_ThresholdGSSetupCost
import Definitions.Def_Foundations_ThresholdGSCompleteTape
import Definitions.Def_Foundations_ThresholdGSPrivateCost

/-! Uniform total cost of the physically composed GS simulator, including
the once-per-run Shamir sampling precision and both adaptive oracle ports. -/
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdGSCompleteCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatSession ThresholdGSCompleteTape
structure Inputs extends toSetup : ThresholdGSSetupCost.Inputs where
  A : Machine 2
  h : ℕ
def size (i : Inputs) := ThresholdGSSetupCost.size i.toSetup+i.A.cost+i.h
private theorem compose {α β : Type} {z : α → ℕ} {s f : β → ℕ} (g : α → β)
    (h : Poly z (s ∘ g)) (hf : Poly s f) : Poly z (f ∘ g) := by
  obtain ⟨K,d,hf⟩ := hf
  exact ((const K).mul ((h.add (const 1)).pow d)).of_le (fun i => hf (g i))

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(machine i.p i.L i.num i.w i.b i.t i.h i.g i.A).cost≤K*(size i+1)^d := by
  change Poly size _
  let setup := Inputs.toSetup
  have z : Poly size (ThresholdGSSetupCost.size ∘ setup) := linear (by intro i;unfold size;dsimp [setup];omega)
  have init : Poly size (fun i => (ThresholdGSInternalSetup.machine i.p i.L i.num i.w i.b i.t i.g).cost) :=
    compose (s:=ThresholdGSSetupCost.size) (f:=fun i => (ThresholdGSInternalSetup.machine i.p i.L i.num i.w i.b i.t i.g).cost) setup z ThresholdGSSetupCost.uniform
  let base := fun i : Inputs => i.toSetup.toInputs
  have zb : Poly size (ThresholdGSFlatCost.size ∘ base) := linear (by intro i;unfold size ThresholdGSSetupCost.size;dsimp [base];omega)
  have n : Poly size (fun i => i.N) := linear (by intro i;unfold size ThresholdGSSetupCost.size ThresholdGSFlatCost.size;omega)
  have m : Poly size (fun i => i.m) := linear (by intro i;unfold size ThresholdGSSetupCost.size ThresholdGSFlatCost.size;omega)
  have w : Poly size (fun i => i.w) := linear (by intro i;unfold size ThresholdGSSetupCost.size ThresholdGSFlatCost.size;omega)
  have b : Poly size (fun i => i.b) := linear (by intro i;unfold size ThresholdGSSetupCost.size ThresholdGSFlatCost.size;omega)
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have h : Poly size Inputs.h := linear (by intro i;unfold size;omega)
  have ar : Poly size (fun i => (ThresholdGSFlatVector.machine i.p i.L i.num i.w i.b).cost) :=
    compose (s:=ThresholdGSFlatCost.size) (f:=fun i => (ThresholdGSFlatVector.machine i.p i.L i.num i.w i.b).cost) base zb ThresholdGSFlatCost.uniform
  have emp : Poly size (fun i => (empty i.N).length) := by simpa [empty,GGM.length_encodeTuple'] using n
  have br : Poly size (fun i => (stage i.p i.L i.num i.w i.b _ (le_refl _)).bound) := by
    apply GQExtractCost.branchP _ (sqStage (rt _ _ ?_ ?_) ar) (rt _ _ ?_ ?_)
    all_goals
      try simp only [ks,ThresholdGSResponsePort.widths,bytes,selectArgs,tuple,width,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have proc : Poly size (fun i => (ThresholdGSLiveSetup.processor (P:=i.P) i.p i.L i.num i.w i.b).bound) := by
    apply sqStage (rt _ _ ?_ ?_) (sqStage (rt _ _ ?_ ?_) br)
    all_goals
      simp only [ThresholdGSLiveSetup.args,ThresholdGSLiveSetup.join,ThresholdGSOracleTape.length,bytes,tuple,width,
        List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have view : Poly size (fun i => viewLen i.N i.m i.w i.b) := by
    simp only [viewLen,vkLen,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have input : Poly size (fun i => bytes [i.w]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have len : Poly size (fun i => ThresholdGSOracleTape.length i.w) := by
    simp only [ThresholdGSOracleTape.length,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have pullP : Poly size (fun i => (route [ThresholdGSOracleTape.length i.w,viewLen i.N i.m i.w i.b] (pull i.N i.m i.w i.b)).bound) := by
    apply rt
    all_goals
      simp only [pull,bytes,tuple,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Option.getD_some,length_toBits]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have ex := ((const GGMHM.KM).mul (((const 100).mul ((h.add view).add (const 1))).pow 2)).of_le
    (fun i => ThresholdGSOracleTape.extract_cost (i.h+viewLen i.N i.m i.w i.b))
  have pp := GenericThresholdSig.KeyGenTape.seqCost (pullP.of_le (fun _ => Stage.cost _)) (proc.of_le (fun _ => Stage.cost _))
  let inst (i : Inputs) : ThresholdGSPrivateCost.Inputs := ⟨ThresholdGSInternalSetup.machine i.p i.L i.num i.w i.b i.t i.g,stages (P:=i.P) i.p i.L i.num i.w i.b i.h,i.A,bytes [i.w],
    max i.h (ThresholdGSOracleTape.length i.w)⟩
  have lim : Poly size (fun i => max i.h (ThresholdGSOracleTape.length i.w)) := (h.add len).of_le (by intro i;omega)
  exact compose (s:=ThresholdGSPrivateCost.size) (f:=fun i => (ThresholdGSPrivateMachine.machine i.I i.P i.A i.N i.L).cost) inst
    (((((init.add ex).add pp).add a).add input).add lim) ThresholdGSPrivateCost.uniform
end Foundations.ThresholdGSCompleteCost
