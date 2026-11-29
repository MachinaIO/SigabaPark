import Definitions.Def_LatticeAttack_Research_Wall1_FullSupportCircuitRelation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit true

/-! Deleting one row lowers rank by at most one; compatibility restricts to deletions. -/
noncomputable section
namespace SigabaNeo.Wall1.RowDeletionRank
open Matrix Submodule Module
open scoped Classical

variable {K : Type*} [Field K] {n r : ℕ}

theorem rank_le_deleted_add_one (M : Matrix (Fin (n+1)) (Fin r) K) (j : Fin (n+1)) :
    M.rank ≤ (M.submatrix j.succAbove id).rank + 1 := by
  have he : Set.range M.row = insert (M.row j)
      (Set.range (M.submatrix j.succAbove id).row) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨j, rfl⟩
      · exact ⟨j.succAbove i, rfl⟩
  have hsingle : finrank K (K ∙ M.row j) ≤ 1 := by
    simpa using finrank_span_le_card ({M.row j} : Set (Fin r → K))
  have hd := finrank_sup_add_finrank_inf_eq (K ∙ M.row j)
    (span K (Set.range (M.submatrix j.succAbove id).row))
  rw [rank_eq_finrank_span_row, he, span_insert]
  rw [rank_eq_finrank_span_row]
  omega

theorem deleted_rank_cases (M : Matrix (Fin (n+1)) (Fin r) K) (j : Fin (n+1))
    (d : ℕ) (hd : M.rank = d+1) :
    (M.submatrix j.succAbove id).rank = d ∨ (M.submatrix j.succAbove id).rank = d+1 := by
  have hlo := rank_le_deleted_add_one M j
  have hhi := rank_submatrix_le M j.succAbove id
  omega

end SigabaNeo.Wall1.RowDeletionRank
namespace SigabaNeo.Wall1.AffineGraphMoments
open Matrix
variable {q m n h : ℕ} [Fact q.Prime]

theorem compatible_delete (z : Fin (h+1) → Point m n q) (j : Fin (h+1))
    (hc : ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin) :
    ∀ i, outputRows (z ∘ j.succAbove) i ∈
      LinearMap.range (inputRows (z ∘ j.succAbove)).mulVecLin := by
  intro i
  obtain ⟨v, hv⟩ := hc i
  refine ⟨v, ?_⟩
  ext a
  exact congrFun hv (j.succAbove a)

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.RowDeletionRank.deleted_rank_cases
#print axioms SigabaNeo.Wall1.AffineGraphMoments.compatible_delete
