import Definitions.Def_LatticeAttack_Research_Wall1_TernaryTheta87
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit true

/-! A binary theta bound for the eighth-order rank-six route. -/
noncomputable section
namespace SigabaNeo.Wall1
open Real

private theorem theta_nonneg (a : ℝ) : 0 ≤ thetaFactor a :=
  tsum_nonneg (fun _ ↦ (exp_pos _).le)

private theorem exp_neg_le_small {s : ℝ} (hs : 11 ≤ s) : exp (-s) ≤ 1/40000 := by
  have he : (8/3 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8/3) he 11
  have he11 : exp (11 : ℝ) = (exp 1)^11 := by simpa using exp_nat_mul (1 : ℝ) 11
  have hbig : (40000 : ℝ) ≤ exp s := by
    have hh := exp_le_exp.mpr hs
    rw [he11] at hh
    norm_num at hp
    linarith
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hbig

private theorem reflected_correction_small {s : ℝ} (hs : 11 ≤ s) :
    1 + 2 * exp (-s) / (1 - exp (-3*s)) ≤ 10001/10000 := by
  have h1 := exp_neg_le_small hs
  have h3 : exp (-3*s) ≤ 1/40000 :=
    (exp_le_exp.mpr (by linarith)).trans h1
  have hd : 0 < 1 - exp (-3*s) := by linarith
  have hdiv : 2 * exp (-s) / (1 - exp (-3*s)) ≤ 1/10000 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  linarith

/-- On the clipped interval, reflection gives a sharp squared theta budget. -/
theorem theta_clipped_sq_budget_77_2000 {d : ℝ} (hd : 0 < d) (h16 : d ≤ 16) :
    (thetaFactor ((77/2000)*d))^2 * d ≤
      ((22/7 : ℝ)/(77/2000)) * (10001/10000)^2 := by
  have ha : 0 < (77/2000 : ℝ)*d := by positivity
  have hpi : Real.pi ≤ (22/7 : ℝ) := by linarith [pi_lt_d6]
  have hs : 11 ≤ Real.pi^2 / ((77/2000)*d) := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [pi_gt_three]
  have hden : 0 < 1 - exp (-3*(Real.pi^2 / ((77/2000)*d))) := by
    have he : exp (-3*(Real.pi^2 / ((77/2000)*d))) < 1 :=
      exp_lt_one_iff.mpr (by linarith)
    linarith
  have ht := thetaFactor_le_reflected_geometric ha
  have hu : thetaFactor ((77/2000)*d) ≤
      sqrt ((22/7)/((77/2000)*d)) * (10001/10000) := by
    apply ht.trans
    apply mul_le_mul
    · apply sqrt_le_sqrt
      exact div_le_div_of_nonneg_right hpi ha.le
    · exact reflected_correction_small hs
    · positivity
    · positivity
  have hsq := pow_le_pow_left₀ (theta_nonneg _) hu 2
  rw [mul_pow, sq_sqrt (by positivity)] at hsq
  have hh := mul_le_mul_of_nonneg_right hsq hd.le
  convert hh using 1 <;> field_simp <;> ring

/-- The two clipped squared lengths retain the binary Gram floor. -/
theorem binary_clipped_product_ge {x y : ℝ} (hx : 4 ≤ x) (hy : 2 ≤ y)
    (hp : 12 ≤ x*y) : 12 ≤ min x 16 * min y 16 := by
  by_cases hX : x ≤ 16 <;> by_cases hY : y ≤ 16
  · simpa [min_eq_left hX, min_eq_left hY] using hp
  · rw [min_eq_left hX, min_eq_right (le_of_not_ge hY)]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hX), min_eq_left hY]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hX), min_eq_right (le_of_not_ge hY)]
    norm_num

/-- Squared GSO floors4,2 and Gram floor12 give a centered theta product at most24. -/
theorem binary_theta_le_24 {α x y : ℝ} (hα : 77/2000 ≤ α)
    (hx : 4 ≤ x) (hy : 2 ≤ y) (hp : 12 ≤ x*y) :
    thetaFactor (α*x) * thetaFactor (α*y) ≤ 24 := by
  let X := min x 16
  let Y := min y 16
  have hX : 0 < X := lt_min (by linarith) (by norm_num)
  have hY : 0 < Y := lt_min (by linarith) (by norm_num)
  have hP : 12 ≤ X*Y := binary_clipped_product_ge hx hy hp
  let K : ℝ := ((22/7)/(77/2000))*(10001/10000)^2
  let T : ℝ := thetaFactor ((77/2000)*X) * thetaFactor ((77/2000)*Y)
  have hbx := theta_clipped_sq_budget_77_2000 hX (min_le_right _ _)
  have hby := theta_clipped_sq_budget_77_2000 hY (min_le_right _ _)
  have hprod : T^2 * (X*Y) ≤ K^2 := by
    have hh := mul_le_mul hbx hby (by positivity) (by positivity)
    convert hh using 1 <;> dsimp [T,K] <;> ring
  have hT : T ≤ 24 := by
    have hsmall : K^2 < 24^2*12 := by norm_num [K]
    have hh := mul_le_mul_of_nonneg_left hP (sq_nonneg T)
    nlinarith
  have htx : thetaFactor (α*x) ≤ thetaFactor ((77/2000)*X) :=
    thetaFactor_antitone_positive (by positivity)
      (mul_le_mul hα (min_le_left _ _) hX.le (by linarith))
  have hty : thetaFactor (α*y) ≤ thetaFactor ((77/2000)*Y) :=
    thetaFactor_antitone_positive (by positivity)
      (mul_le_mul hα (min_le_left _ _) hY.le (by linarith))
  exact (mul_le_mul htx hty (theta_nonneg _) (theta_nonneg _)).trans hT

end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.binary_theta_le_24
