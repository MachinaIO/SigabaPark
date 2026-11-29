import Definitions.Def_WE_QuantumCoset

open AdvancedEncryption.WE.QuantumCoset

theorem solution
    (D : Type*) [Fintype D] (M ρ0 ρ1 : D → ℚ) (ε : ℚ)
    (hM : ∀ x : D, 0 ≤ M x ∧ M x ≤ 1)
    (hdist : l1DensityDist ρ0 ρ1 ≤ ε) :
    |povmExpect M ρ0 - povmExpect M ρ1| ≤ ε := by
  have hsub : povmExpect M ρ0 - povmExpect M ρ1 = ∑ x : D, M x * (ρ0 x - ρ1 x) := by
    unfold povmExpect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsub]
  calc
    |∑ x : D, M x * (ρ0 x - ρ1 x)|
        ≤ ∑ x : D, |M x * (ρ0 x - ρ1 x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : D, |ρ0 x - ρ1 x| := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hM x).1]
      have h1 : M x * |ρ0 x - ρ1 x| ≤ 1 * |ρ0 x - ρ1 x| :=
        mul_le_mul_of_nonneg_right (hM x).2 (abs_nonneg _)
      simpa using h1
    _ = l1DensityDist ρ0 ρ1 := rfl
    _ ≤ ε := hdist
