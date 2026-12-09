import Definitions.Def_Foundations_IntersectionTags

open Foundations.IntersectionTags

theorem Foundations.IntersectionTags.error_count {K X Y : Type} [DecidableEq K] [DecidableEq X]
    [DecidableEq Y] (bits : ℕ) (keys : Finset K) (tag : K → X → Y) (a b : Finset X)
    (hcoll : ∀ x ∈ a \ b, ∀ y ∈ b,
      2 ^ bits * (keys.filter fun k => tag k x = tag k y).card ≤ keys.card) :
    2 ^ bits * (keys.filter fun k => result (tag k) a b ≠ a ∩ b).card ≤
      (a \ b).card * b.card * keys.card := by
  sorry
