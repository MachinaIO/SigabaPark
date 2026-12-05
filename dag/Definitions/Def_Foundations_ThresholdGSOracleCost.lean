import Definitions.Def_Foundations_ThresholdGSOraclePorts
import Definitions.Def_Foundations_GQExtractCost

/-! Uniform total size and clock for the two-port GS machine, including the
coalition share literals, conditional response arithmetic, and adversary. -/
set_option maxHeartbeats 2400000
namespace Foundations.ThresholdGSOracleCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatSession ThresholdGSOracleTape
structure Inputs extends ThresholdGSFlatCost.Inputs where
  modulus : ℕ
  ys : L → ZMod q
  A : Machine 2
  h : ℕ

def size (i : Inputs) := ThresholdGSFlatCost.size i.toInputs+i.A.cost+i.h
private theorem compose {α β : Type} {z : α → ℕ} {u f : β → ℕ} (g : α → β)
    (hu : Poly z (u ∘ g)) (hf : Poly u f) : Poly z (f ∘ g) := by
  obtain ⟨K,d,h⟩ := hf
  exact ((const K).mul ((hu.add (const 1)).pow d)).of_le (fun i => h (g i))

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,
    (reduction (P:=i.modulus) i.p i.L i.num i.w i.b i.h i.ys i.A).cost≤K*(size i+1)^d := by
  change Poly size _
  have z : Poly size (ThresholdGSFlatCost.size ∘ Inputs.toInputs) := linear (by intro i; unfold size;dsimp;omega)
  have n : Poly size (fun i => i.N) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have m : Poly size (fun i => i.m) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have w : Poly size (fun i => i.w) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have b : Poly size (fun i => i.b) := linear (by intro i;unfold size ThresholdGSFlatCost.size;omega)
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have h : Poly size Inputs.h := linear (by intro i;unfold size;omega)
  have ar : Poly size (fun i => (ThresholdGSFlatVector.machine i.p i.L i.num i.w i.b).cost) :=
    compose Inputs.toInputs z ThresholdGSFlatCost.uniform
  have emp : Poly size (fun i => (empty i.N).length) := by
    simpa [empty,GGM.length_encodeTuple'] using n
  have br : Poly size (fun i => (stage i.p i.L i.num i.w i.b _ (le_refl _)).bound) := by
    apply GQExtractCost.branchP _ (sqStage (rt _ _ ?_ ?_) ar) (rt _ _ ?_ ?_)
    all_goals
      try simp only [ks, ThresholdGSResponsePort.widths, bytes, selectArgs, attach, tuple, width,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, length_toBits, PrimeShamirTapeSchemes.pack_length]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rt' : Poly size (fun i => (route [1,i.w,i.w] (attach (P:=i.modulus) i.L i.num i.w i.b i.ys)).bound) := by
    apply rt
    all_goals
      try simp only [ks, ThresholdGSResponsePort.widths, bytes, selectArgs, attach, tuple, width,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, length_toBits, PrimeShamirTapeSchemes.pack_length]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have len : Poly size (fun i => length i.w) := by
    unfold length
    try simp only [ks, ThresholdGSResponsePort.widths, bytes, selectArgs, attach, tuple, width,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, length_toBits, PrimeShamirTapeSchemes.pack_length]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let lim (i : Inputs) := max i.h (length i.w)
  have limP : Poly size lim := (h.add len).of_le (by intro i;unfold lim;omega)
  let D (i : Inputs) := i.A.time+lim i
  have dp : Poly size D := (a.of_le (fun i => (show i.A.time ≤ i.A.cost by unfold Machine.cost;omega))).add limP
  have ex := ((const GGMHM.KM).mul (((const 100).mul (dp.add (const 1))).pow 2)).of_le (fun i => extract_cost (D i))
  have sec := GenericThresholdSig.KeyGenTape.seqCost ex (GenericThresholdSig.KeyGenTape.seqCost
    (rt'.of_le (fun _ => Stage.cost _)) (br.of_le (fun _ => Stage.cost _)))
  let inst (i : Inputs) : ThresholdGSFlatRelayCost.Inputs :=
    ⟨post (P:=i.modulus) i.p i.L i.num i.w i.b (D i) i.ys,i.A,lim i⟩
  exact compose inst (((a.add limP).add ex).add sec) ThresholdGSFlatRelayCost.uniform

end Foundations.ThresholdGSOracleCost
