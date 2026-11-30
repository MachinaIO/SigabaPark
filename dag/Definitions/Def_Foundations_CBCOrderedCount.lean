/-
Portions adapted from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC.
Copyright (c) 2026 Karn Seth. Released under the Apache 2.0 license.
-/
import Definitions.Def_Foundations_CBCOrderedWitness
import Batteries.Tactic.OpenPrivate

/-! # Charge each unordered pair of CBC nodes once -/
namespace Foundations.CBCOrderedCount
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open private cbcNodeSet cbcGoodFunction cbcNodeCollisionEvent card_cbcNodeCollisionEvent from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
variable {n : ℕ}

open Classical in
theorem count {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ) :
    (Finset.univ.filter (fun g : BitString n → BitString n =>
      ¬ cbcGoodFunction inputs g)).card * 2 ^ n * 2 ≤
        (cbcNodeSet inputs).card ^ 2 * Fintype.card (BitString n → BitString n) := by
  let S := cbcNodeSet inputs
  let P := (S ×ˢ S).filter fun uv => CBCOrderedWitness.before uv.1 uv.2
  have twice : P.card * 2 ≤ S.card ^ 2 := by
    let swap : (List (BitString n) × List (BitString n)) ↪ (List (BitString n) × List (BitString n)) := ⟨Prod.swap,Prod.swap_injective⟩
    have dis : Disjoint P (P.map swap) := by
      rw [Finset.disjoint_left]
      intro z hz hm
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hm
      exact CBCOrderedWitness.asymmetric (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hz).2
    have incl : P ∪ P.map swap ⊆ S ×ˢ S := by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
        have e := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
        exact Finset.mem_product.mpr ⟨e.2,e.1⟩
    have h := Finset.card_le_card incl
    rw [Finset.card_union_of_disjoint dis,Finset.card_map,Finset.card_product] at h
    simpa [sq,Nat.mul_two] using h
  have hsub : Finset.univ.filter
      (fun g : BitString n → BitString n => ¬ cbcGoodFunction inputs g) ⊆
      P.biUnion
        (fun uv => Finset.univ.filter
          (fun g : BitString n → BitString n => cbcNodeCollisionEvent g uv.1 uv.2)) := by
    intro g hg; rw [Finset.mem_filter] at hg; replace hg := hg.2
    simp only [cbcGoodFunction] at hg; push Not at hg
    obtain ⟨u, hu, v, hv, huv, hc⟩ := hg
    obtain ⟨u', hu', v', hv', order, hE⟩ :=
      CBCOrderedWitness.witness inputs g (max u.length v.length) u hu v hv huv hc
        (le_max_left _ _) (le_max_right _ _)
    simp only [P,S,Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨(u', v'), ⟨⟨hu', hv'⟩,order⟩, hE⟩
  suffices sumBound : (Finset.univ.filter (fun g : BitString n → BitString n => ¬ cbcGoodFunction inputs g)).card * 2^n ≤ P.card * Fintype.card (BitString n → BitString n) by
    exact (Nat.mul_le_mul_right 2 sumBound).trans ((Nat.mul_right_comm _ _ _).le.trans (Nat.mul_le_mul_right _ twice))
  calc (Finset.univ.filter
        (fun g : BitString n → BitString n => ¬ cbcGoodFunction inputs g)).card * 2 ^ n
      ≤ (P.biUnion
        (fun uv => Finset.univ.filter
          (fun g : BitString n → BitString n =>
            cbcNodeCollisionEvent g uv.1 uv.2))).card * 2 ^ n :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ uv ∈ P,
          (Finset.univ.filter (fun g : BitString n → BitString n =>
            cbcNodeCollisionEvent g uv.1 uv.2)).card) * 2 ^ n :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ uv ∈ P,
          (Finset.univ.filter (fun g : BitString n → BitString n =>
            cbcNodeCollisionEvent g uv.1 uv.2)).card * 2 ^ n :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _uv ∈ P,
          Fintype.card (BitString n → BitString n) :=
        Finset.sum_le_sum (fun uv _ => card_cbcNodeCollisionEvent uv.1 uv.2)
    _ = P.card * Fintype.card (BitString n → BitString n) := by
        simp [Finset.card_product, sq]

end Foundations.CBCOrderedCount
