import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.Def_Foundations_IntersectionTags

open Foundations.IntersectionTags

theorem solution {K X Y : Type} [DecidableEq K] [DecidableEq X]
    [DecidableEq Y] (bits : ℕ) (keys : Finset K) (tag : K → X → Y) (a b : Finset X)
    (hcoll : ∀ x ∈ a \ b, ∀ y ∈ b,
      2 ^ bits * (keys.filter fun k => tag k x = tag k y).card ≤ keys.card) :
    2 ^ bits * (keys.filter fun k => result (tag k) a b ≠ a ∩ b).card ≤
      (a \ b).card * b.card * keys.card := by
  let pairs := (a \ b) ×ˢ b
  let collisions := fun (p : X × X) => keys.filter fun k => tag k p.1 = tag k p.2
  have hsub : (keys.filter fun k => result (tag k) a b ≠ a ∩ b) ⊆
      pairs.biUnion collisions := by
    intro k hk
    obtain ⟨hkey, hbad⟩ := Finset.mem_filter.mp hk
    by_contra hnone
    apply hbad
    ext x
    constructor
    · intro hmatch
      obtain ⟨ha, hm⟩ := Finset.mem_filter.mp hmatch
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
      refine Finset.mem_inter.mpr ⟨ha, ?_⟩
      by_contra hxb
      exact hnone (Finset.mem_biUnion.mpr ⟨(x, y),
        Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hxb⟩, hy⟩,
        Finset.mem_filter.mpr ⟨hkey, heq.symm⟩⟩)
    · intro hx
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_filter.mpr ⟨ha, Finset.mem_image_of_mem _ hb⟩
  calc
    _ ≤ 2 ^ bits * (∑ p ∈ pairs, (collisions p).card) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ p ∈ pairs, 2 ^ bits * (collisions p).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ pairs, keys.card := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact hcoll p.1 hx p.2 hy
    _ = _ := by simp [pairs]
