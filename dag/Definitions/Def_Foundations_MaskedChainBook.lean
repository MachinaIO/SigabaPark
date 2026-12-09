import Definitions.Def_Foundations_MaskedChainLoss
import Definitions.Def_Foundations_MaskedChainPadding

/-! # TCR of the bit-string construction with the book's length-strengthening padding -/
namespace Foundations.MaskedChainPlant
open Foundations.MerkleDamgard
variable {R B D : Type} [AddCommGroup D] [DecidableEq D] [Fintype D] [Fintype R] [Nonempty R]
variable [Fintype B] [Nonempty B]

theorem masked_tcr (q : Params) (valid : q.Valid) (H : B → D × List Bool → D) (iv : D)
    (first : R → Text q)
    (second : R → B → Key (Fin (Nat.log2 (numBlocks q q.maxLen)+1)) D → Text q) :
    let L := numBlocks q q.maxLen
    let d := Nat.log2 L
    let P := strengthening q valid
    let den : ℚ := Fintype.card R * Fintype.card B * Fintype.card (Key (Fin (d+1)) D)
    let outerWins := ∑ r, ∑ b, ∑ k : Key (Fin (d+1)) D, score (outer P H iv first second r b k)
    let innerWins := ∑ r, ∑ b, ∑ i : Fin L, ∑ z : Key (Fin (d+1)) D,
      score ((extracted (Nat.lt_log2_self (n := L)) P H iv first second r i z b).isSome = true)
    (outerWins:ℚ)/den ≤ L*((innerWins:ℚ)/(L*den)) := by
  intro L d P den outerWins innerWins
  have hlen (r : R) : P.len (first r) ≤ L := by
    change (blocks q (pad q (first r).val)).length ≤ numBlocks q q.maxLen
    rw [(blocks_pad q valid.1 _).2.2]
    exact Nat.div_le_div_right (by have := (first r).property; omega)
  have hpos := P.pos (first (Classical.arbitrary R))
  exact advantage (Nat.lt_log2_self (n := L)) P H iv first second (lt_of_lt_of_le hpos (hlen _)) hlen
end Foundations.MaskedChainPlant
