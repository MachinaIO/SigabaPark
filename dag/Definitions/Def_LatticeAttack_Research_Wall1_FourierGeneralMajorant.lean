import Definitions.Def_LatticeAttack_Research_Wall1_FourierFourthMajorant
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit true

/-! Arbitrary-degree mixed-product bounds for permutations of Fourier coefficients. -/
noncomputable section
namespace SigabaNeo.Wall1.FourierGeneralMajorant
open Finset

lemma prod_le_average_powers {h : ℕ} (hh : 0 < h) (x : Fin h → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ (h : ℝ)⁻¹ * ∑ i, (x i)^h := by
  have hn : (h : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  have hw : (∑ _i : Fin h, (h : ℝ)⁻¹) = 1 := by simp [hn]
  have ha := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : Fin h ↦ (h : ℝ)⁻¹) (fun i ↦ (x i)^h)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg h)) hw (fun i _ ↦ pow_nonneg (hx i) h)
  simpa only [Real.pow_rpow_inv_natCast (hx _) (Nat.ne_of_gt hh), ← mul_sum] using ha

/-- Every number of permutations obeys the corresponding power-sum bound. -/
theorem sum_permuted_product_le {α : Type*} [Fintype α] {h : ℕ} (hh : 0 < h)
    (f : α → ℝ) (hf : ∀ t, 0 ≤ f t) (p : Fin h → Equiv.Perm α) :
    (∑ t, ∏ i, f (p i t)) ≤ ∑ t, (f t)^h := by
  calc
    _ ≤ ∑ t, (h : ℝ)⁻¹ * ∑ i, (f (p i t))^h :=
      sum_le_sum (fun t _ ↦ prod_le_average_powers hh _ (fun i ↦ hf _))
    _ = (h : ℝ)⁻¹ * ∑ i, ∑ t, (f (p i t))^h := by rw [← mul_sum, sum_comm]
    _ = (h : ℝ)⁻¹ * ∑ _i : Fin h, ∑ t, (f t)^h := by
      congr 1
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp (p i) (fun t ↦ (f t)^h)
    _ = _ := by simp [Nat.ne_of_gt hh]

/-- An arbitrary unit-bounded phase does not change the power-sum majorant. -/
theorem norm_sum_phased_product_le {α : Type*} [Fintype α] {h : ℕ} (hh : 0 < h)
    (F phase : α → ℂ) (hp : ∀ t, ‖phase t‖ ≤ 1) (p : Fin h → Equiv.Perm α) :
    ‖∑ t, phase t * ∏ i, F (p i t)‖ ≤ ∑ t, ‖F t‖^h := by
  calc
    _ ≤ ∑ t, ‖phase t * ∏ i, F (p i t)‖ := norm_sum_le _ _
    _ ≤ ∑ t, ∏ i, ‖F (p i t)‖ := by
      apply sum_le_sum
      intro t _
      rw [norm_mul, norm_prod]
      exact (mul_le_mul_of_nonneg_right (hp t) (prod_nonneg (fun i _ ↦ norm_nonneg _))).trans_eq
        (one_mul _)
    _ ≤ _ := sum_permuted_product_le hh (fun t ↦ ‖F t‖) (fun t ↦ norm_nonneg _) p

/-- Nonzero multiplicative coefficients give permutations over any finite field. -/
theorem norm_sum_multiplicative_product_le {K : Type*} [GroupWithZero K] [Fintype K]
    {h : ℕ} (hh : 0 < h) (F phase : K → ℂ) (hp : ∀ t, ‖phase t‖ ≤ 1)
    (a : Fin h → K) (ha : ∀ i, a i ≠ 0) :
    ‖∑ t, phase t * ∏ i, F (a i*t)‖ ≤ ∑ t, ‖F t‖^h :=
  norm_sum_phased_product_le hh F phase hp (fun i ↦ Equiv.mulLeft₀ (a i) (ha i))

end SigabaNeo.Wall1.FourierGeneralMajorant
#print axioms SigabaNeo.Wall1.FourierGeneralMajorant.norm_sum_multiplicative_product_le
