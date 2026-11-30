import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem solution
    {K : Type*} [CommRing K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (h_yes : isRankOne u v (linComb w M))
    (A dA : Matrix (Fin 2) (Fin d) K) (B dB : Matrix (Fin d) (Fin 2) K) :
    adj2Trace
      (∑ j : Fin L, w j • rectCompress A B (M j))
      (∑ j : Fin L, w j • (rectCompress dA B (M j) + rectCompress A dB (M j))) = 0 := by
  have h_factor : ∀ (P : Matrix (Fin 2) (Fin d) K) (Q : Matrix (Fin d) (Fin 2) K) (i k : Fin 2),
      (∑ j : Fin L, w j • rectCompress P Q (M j)) i k =
        (∑ r : Fin d, P i r * u r) * (∑ c : Fin d, v c * Q c k) := by
    intro P Q i k
    have h_lin : ∑ j : Fin L, w j • rectCompress P Q (M j) = P * linComb w M * Q := by
      unfold rectCompress linComb
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h_lin]
    unfold isRankOne at h_yes
    rw [h_yes]
    calc
      (P * Matrix.of (fun r c => u r * v c) * Q) i k
          = ∑ c : Fin d, (∑ r : Fin d, P i r * (u r * v c)) * Q c k := by
            simp only [Matrix.mul_apply, Matrix.of_apply]
      _ = ∑ c : Fin d, ∑ r : Fin d, (P i r * u r) * (v c * Q c k) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ c : Fin d, (∑ r : Fin d, P i r * u r) * (v c * Q c k) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_mul]
      _ = (∑ r : Fin d, P i r * u r) * ∑ c : Fin d, v c * Q c k := by
            rw [← Finset.mul_sum]
  have h_dZ : ∑ j : Fin L, w j • (rectCompress dA B (M j) + rectCompress A dB (M j)) =
      (∑ j : Fin L, w j • rectCompress dA B (M j)) +
      (∑ j : Fin L, w j • rectCompress A dB (M j)) := by
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib]
  rw [h_dZ]
  unfold adj2Trace
  simp only [Matrix.add_apply]
  rw [h_factor A B 0 0, h_factor A B 0 1, h_factor A B 1 0, h_factor A B 1 1]
  rw [h_factor dA B 0 0, h_factor dA B 0 1, h_factor dA B 1 0, h_factor dA B 1 1]
  rw [h_factor A dB 0 0, h_factor A dB 0 1, h_factor A dB 1 0, h_factor A dB 1 1]
  ring
