import Definitions.Def_LatticeAttack_Research_Wall1_AffineGraphMoments

set_option autoImplicit true

/-! A row circuit has a full-support relation normalized at any prescribed coordinate. -/
noncomputable section
namespace SigabaNeo.Wall1.FullSupportCircuitRelation
open Finset Matrix
open scoped Classical

variable {K : Type*} [Field K] {n r : ℕ}

lemma rows_independent_of_rank (M : Matrix (Fin n) (Fin r) K) (h : M.rank = n) :
    LinearIndependent K M.row := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  unfold Set.finrank
  rw [← Matrix.rank_eq_finrank_span_row, h]
  simp

/-- Removing any one row leaves an independent family, so no coefficient can vanish. -/
theorem relation_full_support (M : Matrix (Fin (n+1)) (Fin r) K)
    (hdel : ∀ j : Fin (n+1), (M.submatrix j.succAbove id).rank = n)
    (g : Fin (n+1) → K) (hg : (∑ i, g i • M.row i) = 0)
    (hne : ∃ i, g i ≠ 0) : ∀ i, g i ≠ 0 := by
  intro j hj
  have hi := rows_independent_of_rank (M.submatrix j.succAbove id) (hdel j)
  have hs : (∑ i : Fin n, g (j.succAbove i) • (M.submatrix j.succAbove id).row i) = 0 := by
    have hrow (i : Fin n) : (M.submatrix j.succAbove id).row i = M.row (j.succAbove i) := by
      funext l
      rfl
    simp_rw [hrow]
    rw [Fin.sum_univ_succAbove _ j] at hg
    simpa only [hj, zero_smul, zero_add, add_zero ] using hg
  have hz := Fintype.linearIndependent_iff.mp hi (fun i ↦ g (j.succAbove i)) hs
  obtain ⟨k, hk⟩ := hne
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · exact hk hj
  · exact hk (hz i)

/-- A dependent row circuit has a full-support relation with the chosen coefficient equal to one. -/
theorem exists_normalized_relation (M : Matrix (Fin (n+1)) (Fin r) K)
    (hr : M.rank < n+1) (hdel : ∀ j : Fin (n+1), (M.submatrix j.succAbove id).rank = n)
    (j : Fin (n+1)) :
    ∃ c : Fin (n+1) → K, c j = 1 ∧ (∀ i, c i ≠ 0) ∧ (∑ i, c i • M.row i) = 0 := by
  have hdep : ¬ LinearIndependent K M.row := by
    intro hi
    have he := hi.rank_matrix
    simp only [Fintype.card_fin] at he
    omega
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hs := relation_full_support M hdel g hg ⟨k,hk⟩
  refine ⟨fun i ↦ (g j)⁻¹*g i, inv_mul_cancel₀ (hs j), ?_, ?_⟩
  · intro i
    exact mul_ne_zero (inv_ne_zero (hs j)) (hs i)
  · calc
      _ = (g j)⁻¹ • ∑ i, g i • M.row i := by simp only [smul_sum, mul_smul]
      _ = 0 := by rw [hg, smul_zero]

end SigabaNeo.Wall1.FullSupportCircuitRelation
#print axioms SigabaNeo.Wall1.FullSupportCircuitRelation.exists_normalized_relation
