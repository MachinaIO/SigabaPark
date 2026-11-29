import Definitions.Def_LatticeAttack_Research_Wall1_RectangularLLLProfile
import Definitions.Def_LatticeAttack_Research_Wall1_PrefixLLLGram

/-! Original-row energy budgets for reduced rectangular pairs. -/
noncomputable section
set_option autoImplicit false
namespace SigabaNeo.LLL.Algorithm
open InnerProductSpace Matrix
open scoped RealInnerProductSpace

private theorem binary_dot_cast {d : ℕ} (x y : Fin d → ℚ) :
    (dot x y : ℝ) = ⟪realVec y, realVec x⟫_ℝ := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, realVec]

/-- The second original row is bounded using the Gram determinant and size reduction. -/
theorem reduced_binary_second_energy {d : ℕ} (C : Rows 2 d) (hr : Reduced C)
    (hx : 0 < ‖realRows C 0‖^2) :
    ‖realRows C 1‖^2 ≤ (Matrix.gram ℝ (realRows C)).det / ‖realRows C 0‖^2 +
      ‖realRows C 0‖^2 / 4 := by
  have hm : (mu C 1 0 : ℝ) =
      ⟪realRows C 0, realRows C 1⟫ / ‖realRows C 0‖^2 := by
    have hz : gramSchmidt ℝ (realRows C) 0 = realRows C 0 := gramSchmidt_bot ℝ _
    rw [mu, Rat.cast_div, binary_dot_cast, normSq_real, starRow_cast, hz]
    rfl
  have hs : |(mu C 1 0 : ℝ)| ≤ 1/2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (hr.1 1 0 (by decide))
  have hsq : (mu C 1 0 : ℝ)^2 ≤ 1/4 := by
    have H := pow_le_pow_left₀ (abs_nonneg (mu C 1 0 : ℝ)) hs 2
    norm_num only [sq_abs] at H
    linarith
  have hmul : (mu C 1 0 : ℝ) * ‖realRows C 0‖^2 =
      ⟪realRows C 0, realRows C 1⟫ := (eq_div_iff hx.ne').mp hm
  have hprod := mul_le_mul_of_nonneg_right hsq (sq_nonneg (‖realRows C 0‖^2))
  have hg : (Matrix.gram ℝ (realRows C)).det =
      ‖realRows C 0‖^2 * ‖realRows C 1‖^2 - ⟪realRows C 0, realRows C 1⟫^2 := by
    simp only [Matrix.det_fin_two, Matrix.gram_apply, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (realRows C 1) (realRows C 0)]
    ring
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hx).mpr
  have hm2 := congrArg (fun z : ℝ ↦ z^2) hmul
  rw [mul_pow] at hm2
  nlinarith

/-- The first squared row energy squared is at most twice the pair's Gram determinant. -/
theorem reduced_binary_first_energy {d : ℕ} (C : Rows 2 d) (hr : Reduced C) :
    (‖realRows C 0‖^2)^2 ≤ 2*(Matrix.gram ℝ (realRows C)).det := by
  have hhalf := reduced_half_step C hr 0 1 (by rfl)
  have hg := prefix_gram_eq_orthogonal_product C (1 : Fin 2)
  have hp : prefixRows C (1 : Fin 2) = C := by ext i j; rfl
  rw [hp] at hg
  have hz : gramSchmidt ℝ (realRows C) 0 = realRows C 0 := gramSchmidt_bot ℝ _
  rw [hz] at hhalf
  have hge : (Matrix.gram ℝ (realRows C)).det =
      ‖realRows C 0‖^2 * ‖gramSchmidt ℝ (realRows C) 1‖^2 := by
    simpa [Fin.prod_univ_succ, hz] using hg
  nlinarith [sq_nonneg ‖realRows C 0‖]

end SigabaNeo.LLL.Algorithm
#print axioms SigabaNeo.LLL.Algorithm.reduced_binary_second_energy
#print axioms SigabaNeo.LLL.Algorithm.reduced_binary_first_energy
