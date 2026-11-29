import Definitions.Def_LatticeAttack_Research_Wall1_RowDeletionRank

set_option autoImplicit true

/-! A rank-deficient row family admits a rank-preserving deletion and normalized relation. -/
noncomputable section
namespace SigabaNeo.Wall1.RedundantRowRelation
open Finset Matrix Submodule
open scoped Classical
variable {K : Type*} [Field K] {n r : ℕ}

/-- A dependence normalized at the removed row preserves the full row span. -/
theorem deleted_span_eq (M : Matrix (Fin (n+1)) (Fin r) K) (j : Fin (n+1))
    (c : Fin (n+1) → K) (hj : c j = 1) (hs : (∑ i, c i • M.row i) = 0) :
    span K (Set.range (M.submatrix j.succAbove id).row) = span K (Set.range M.row) := by
  let S := span K (Set.range (M.submatrix j.succAbove id).row)
  have hsum : (∑ i : Fin n, c (j.succAbove i) • M.row (j.succAbove i)) ∈ S := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact subset_span ⟨i, rfl⟩
  have hrow : M.row j = -(∑ i : Fin n, c (j.succAbove i) • M.row (j.succAbove i)) := by
    rw [Fin.sum_univ_succAbove _ j, hj, one_smul] at hs
    exact eq_neg_of_add_eq_zero_left hs
  apply le_antisymm
  · apply span_mono
    rintro x ⟨i, rfl⟩
    exact ⟨j.succAbove i, rfl⟩
  · apply span_le.mpr
    rintro x ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · rw [hrow]
      exact S.neg_mem hsum
    · exact subset_span ⟨i, rfl⟩

/-- Some row of every dependent family can be deleted without lowering its rank. -/
theorem exists_normalized_deletion (M : Matrix (Fin (n+1)) (Fin r) K)
    (hr : M.rank < n+1) :
    ∃ (j : Fin (n+1)) (c : Fin (n+1) → K), c j = 1 ∧
      (∑ i, c i • M.row i) = 0 ∧ (M.submatrix j.succAbove id).rank = M.rank := by
  have hdep : ¬ LinearIndependent K M.row := by
    intro hi
    have he := hi.rank_matrix
    simp only [Fintype.card_fin] at he
    omega
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c := fun i ↦ (g j)⁻¹ * g i
  have hcj : c j = 1 := inv_mul_cancel₀ hj
  have hcs : (∑ i, c i • M.row i) = 0 := by
    calc
      _ = (g j)⁻¹ • ∑ i, g i • M.row i := by simp only [c, smul_sum, mul_smul]
      _ = 0 := by rw [hg, smul_zero]
  refine ⟨j, c, hcj, hcs, ?_⟩
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row, deleted_span_eq M j c hcj hcs]

end SigabaNeo.Wall1.RedundantRowRelation
#print axioms SigabaNeo.Wall1.RedundantRowRelation.exists_normalized_deletion
