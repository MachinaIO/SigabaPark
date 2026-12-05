import Definitions.Def_Foundations_ThresholdGSInternalSetup

/-! Uniform whole-machine cost for sampling the coalition's shares and
building the initial public verification vector from the ordinary key. -/
set_option maxHeartbeats 2200000
namespace Foundations.ThresholdGSSetupCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSInternalSetup PrimeShamirTapeSchemes
structure Inputs extends ThresholdGSFlatCost.Inputs where
  P : ℕ
  g : (ZMod P)ˣ
  t : ℕ

def size (i : Inputs) := ThresholdGSFlatCost.size i.toInputs+i.t+i.p.threshold

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(machine i.p i.L i.num i.w i.b i.t i.g).cost≤K*(size i+1)^d := by
  change Poly size _
  have m : Poly size (fun i => i.m) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have w : Poly size (fun i => i.w) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have b : Poly size (fun i => i.b) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have t : Poly size Inputs.t := linear (by intro i;unfold size;omega)
  have k : Poly size (fun i => i.p.threshold) := linear (by intro i;unfold size;omega)
  obtain ⟨K,d,h⟩ := ThresholdGSFlatCost.uniform
  have v : Poly size (fun i => (ThresholdGSFlatVector.machine i.p i.L i.num i.w i.b).cost) :=
    ⟨K,d,fun i => (h i.toInputs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩
  have sh : Poly size (fun i => (sharing i.b i.t (sampleRows i.p i.L i.num)).cost) := by
    have cap : Poly size (fun i => 1000000000000000000*(i.b+PrimeShamirTape.work i.b
        (i.b+i.t*i.p.threshold) i.m (i.t*i.p.threshold)+10)^3) := by
      unfold PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
    exact cap.of_le (fun i => sharing_cost i.b i.t (sampleRows i.p i.L i.num))
  have fork : Poly size (fun i => (route [i.w] (firstInput i.b)).bound) := by
    apply rt <;> simp only [firstInput,tuple,bytes,width,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
      List.getElem?_cons_zero,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  have bytesP : Poly size (fun i => bytes [i.b,i.w]) := by
    simp only [bytes,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  have saveP : Poly size (fun i => (save [i.b*i.m,i.w] (vectorInput i.w i.g)
      ⟨ThresholdGSFlatVector.machine i.p i.L i.num i.w i.b,_,le_refl _⟩).bound) := by
    apply sv _ _ _ ?_ ?_ v
    all_goals simp only [bytes,width,vectorInput,tuple,ThresholdRSAUnitTape.word,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add
  exact GenericThresholdSig.KeyGenTape.seqCost
    (GenericThresholdSig.KeyGenTape.seqCost (fork.of_le (fun _ => Stage.cost _)) (GenericThresholdDec.UniformCost.carry sh bytesP))
    (saveP.of_le (fun _ => Stage.cost _))
end Foundations.ThresholdGSSetupCost
