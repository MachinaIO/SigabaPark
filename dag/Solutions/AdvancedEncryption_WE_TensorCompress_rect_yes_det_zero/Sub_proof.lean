import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem solution
    {K : Type*} [CommRing K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (h_yes : isRankOne u v (linComb w M))
    (A : Matrix (Fin 2) (Fin d) K) (B : Matrix (Fin d) (Fin 2) K) :
    Matrix.det (∑ j : Fin L, w j • rectCompress A B (M j)) = 0 := by
  have h_lin : ∑ j : Fin L, w j • rectCompress A B (M j) = A * linComb w M * B := by
    unfold rectCompress linComb
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  let x : Fin 2 → K := fun i => ∑ r : Fin d, A i r * u r
  let y : Fin 2 → K := fun j => ∑ c : Fin d, v c * B c j
  have h_entry : ∀ i j : Fin 2,
      (A * Matrix.of (fun r c => u r * v c) * B) i j = x i * y j := by
    intro i j
    calc
      (A * Matrix.of (fun r c => u r * v c) * B) i j
          = ∑ c : Fin d, (∑ r : Fin d, A i r * (u r * v c)) * B c j := by
            simp only [Matrix.mul_apply, Matrix.of_apply]
      _ = ∑ c : Fin d, ∑ r : Fin d, (A i r * u r) * (v c * B c j) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ c : Fin d, (∑ r : Fin d, A i r * u r) * (v c * B c j) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_mul]
      _ = (∑ r : Fin d, A i r * u r) * ∑ c : Fin d, v c * B c j := by
            rw [← Finset.mul_sum]
  rw [h_lin]
  unfold isRankOne at h_yes
  rw [h_yes, Matrix.det_fin_two]
  rw [h_entry 0 0, h_entry 1 1, h_entry 0 1, h_entry 1 0]
  ring
