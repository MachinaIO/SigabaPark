import Definitions.Def_Foundations_MaskedChainBook

open Cslib Foundations Foundations.MaskedChainPlant Foundations.MerkleDamgard

theorem Foundations.MaskedChainPlant.length_strengthened_tcr {R B D : Type} [AddCommGroup D] [DecidableEq D] [Fintype D] [Fintype R] [Nonempty R] [Fintype B] [Nonempty B] (q : Params) (valid : q.Valid) (H : B → D × List Bool → D) (iv : D)
    (first : R → Text q)
    (second : R → B → Key (Fin (Nat.log2 (numBlocks q q.maxLen)+1)) D → Text q) :
    let L := numBlocks q q.maxLen
    let d := Nat.log2 L
    let P := strengthening q valid
    let den : ℚ := Fintype.card R * Fintype.card B * Fintype.card (Key (Fin (d+1)) D)
    let outerWins := ∑ r, ∑ b, ∑ k : Key (Fin (d+1)) D, score (outer P H iv first second r b k)
    let innerWins := ∑ r, ∑ b, ∑ i : Fin L, ∑ z : Key (Fin (d+1)) D,
      score ((extracted (Nat.lt_log2_self (n := L)) P H iv first second r i z b).isSome = true)
    (outerWins:ℚ)/den ≤ L*((innerWins:ℚ)/(L*den)) := by sorry
