import Definitions.Def_LatticeAttack_Research_Wall1_RowDeletionRank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit true

/-! Count all deletions preserving rank instead of selecting just one. -/
noncomputable section
namespace SigabaNeo.Wall1.RowDeletionRank
open Finset Matrix Submodule
open scoped Classical
variable {K : Type*} [Field K] {n r : ℕ}

/-- At least nullity many rows can be removed without decreasing row rank. -/
theorem rank_preserving_deletions_card (M : Matrix (Fin (n+1)) (Fin r) K) :
    n+1-M.rank ≤ (univ.filter (fun j : Fin (n+1) ↦
      (M.submatrix j.succAbove id).rank = M.rank)).card := by
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  letI : Fintype ι := Fintype.ofInjective a ha
  let B : Finset (Fin (n+1)) := univ.image a
  have hB : B.card = M.rank := by
    rw [show B.card = Fintype.card ι by simp [B, card_image_of_injective _ ha]]
    rw [rank_eq_finrank_span_row, ← hspan]
    exact (finrank_span_eq_card hli).symm
  have hsub : univ \ B ⊆ univ.filter (fun j : Fin (n+1) ↦
      (M.submatrix j.succAbove id).rank = M.rank) := by
    intro j hj
    have hjB := (mem_sdiff.mp hj).2
    have hs : span K (Set.range (M.row ∘ a)) ≤
        span K (Set.range (M.submatrix j.succAbove id).row) := by
      apply span_mono
      rintro x ⟨i, rfl⟩
      have hne : a i ≠ j := by
        intro he
        apply hjB
        exact mem_image.mpr ⟨i, mem_univ _, he⟩
      rcases Fin.eq_self_or_eq_succAbove j (a i) with he | ⟨b, hb⟩
      · exact False.elim (hne he)
      · exact ⟨b, by simp only [Function.comp_apply]; rw [hb]; rfl⟩
    have hs' : span K (Set.range (M.submatrix j.succAbove id).row) ≤
        span K (Set.range M.row) := by
      apply span_mono
      rintro x ⟨i, rfl⟩
      exact ⟨j.succAbove i, rfl⟩
    have he := le_antisymm hs' (hspan ▸ hs)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row, he]
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hB] at hc
  exact hc

end SigabaNeo.Wall1.RowDeletionRank
#print axioms SigabaNeo.Wall1.RowDeletionRank.rank_preserving_deletions_card
