import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem solution
    {K : Type*} [CommRing K] [IsDomain K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (hw : ∃ j₀ : Fin L, w j₀ ≠ 0)
    (h_yes : isRankOne u v (linComb w M))
    (A : Matrix (Fin 2) (Fin d) K) :
    ∃ c : Fin 2 × Fin L → K,
      (∃ p : Fin 2 × Fin L, c p ≠ 0) ∧
      (∀ col : Fin d, ∑ p : Fin 2 × Fin L, c p * stackedRow A M p col = 0) := by
  let x : Fin 2 → K := fun t => ∑ r : Fin d, A t r * u r
  have hα : ∃ α : Fin 2 → K, (∃ t₀ : Fin 2, α t₀ ≠ 0) ∧ α 0 * x 0 + α 1 * x 1 = 0 := by
    by_cases hx0 : x 0 = 0
    · refine ⟨fun t => if t = 0 then (1 : K) else 0, ⟨0, by simp⟩, ?_⟩
      simp [hx0]
    · refine ⟨fun t => if t = 0 then -x 1 else x 0, ⟨1, by simp [hx0]⟩, ?_⟩
      simp
      ring
  obtain ⟨α, ⟨t₀, hα0⟩, hα_orth⟩ := hα
  obtain ⟨j₀, hw0⟩ := hw
  refine ⟨fun p => α p.1 * w p.2, ⟨(t₀, j₀), mul_ne_zero hα0 hw0⟩, ?_⟩
  intro col
  rw [Fintype.sum_prod_type]
  have h_inner : ∀ t : Fin 2,
      ∑ j : Fin L, (α t * w j) * stackedRow A M (t, j) col = α t * x t * v col := by
    intro t
    calc
      ∑ j : Fin L, (α t * w j) * stackedRow A M (t, j) col
          = ∑ j : Fin L, ∑ r : Fin d, (α t * A t r) * (w j * M j r col) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold stackedRow
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin d, ∑ j : Fin L, (α t * A t r) * (w j * M j r col) := by
            rw [Finset.sum_comm]
      _ = ∑ r : Fin d, (α t * A t r) * (∑ j : Fin L, w j * M j r col) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ r : Fin d, (α t * A t r) * (u r * v col) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hrc : (linComb w M) r col = u r * v col := by
              unfold isRankOne at h_yes
              rw [h_yes]
              simp only [Matrix.of_apply]
            have hsum : ∑ j : Fin L, w j * M j r col = (linComb w M) r col := by
              unfold linComb
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            rw [hsum, hrc]
      _ = α t * (∑ r : Fin d, A t r * u r) * v col := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = α t * x t * v col := rfl
  simp_rw [h_inner]
  rw [Fin.sum_univ_two]
  calc
    α 0 * x 0 * v col + α 1 * x 1 * v col
        = (α 0 * x 0 + α 1 * x 1) * v col := by ring
    _ = 0 * v col := by rw [hα_orth]
    _ = 0 := by ring
