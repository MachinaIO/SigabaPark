import Definitions.Def_LatticeAttack_Research_Wall1_TernaryThetaClipping
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit true

/-! A conditional ternary theta bound with an explicit constant below 87. -/
noncomputable section
namespace SigabaNeo.Wall1
open Real

private theorem theta_nonneg (a : ℝ) : 0 ≤ thetaFactor a :=
  tsum_nonneg (fun _ ↦ (exp_pos _).le)

/-- Increasing the inverse squared scale decreases the centered theta factor. -/
theorem thetaFactor_antitone_positive {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    thetaFactor b ≤ thetaFactor a := by
  apply (summable_int_gauss (ha.trans_le hab)).tsum_le_tsum _ (summable_int_gauss ha)
  intro k
  apply exp_le_exp.mpr
  nlinarith [sq_nonneg (k : ℝ)]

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
theorem theta_clipped_sq_budget {d : ℝ} (hd : 0 < d) (h16 : d ≤ 16) :
    (thetaFactor ((101/2000)*d))^2 * d ≤
      ((22/7 : ℝ)/(101/2000)) * (10001/10000)^2 := by
  have ha : 0 < (101/2000 : ℝ)*d := by positivity
  have hpi : Real.pi ≤ (22/7 : ℝ) := by linarith [pi_lt_d6]
  have hs : 11 ≤ Real.pi^2 / ((101/2000)*d) := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [pi_gt_three]
  have hden : 0 < 1 - exp (-3*(Real.pi^2 / ((101/2000)*d))) := by
    have he : exp (-3*(Real.pi^2 / ((101/2000)*d))) < 1 :=
      exp_lt_one_iff.mpr (by linarith)
    linarith
  have ht := thetaFactor_le_reflected_geometric ha
  have hu : thetaFactor ((101/2000)*d) ≤
      sqrt ((22/7)/((101/2000)*d)) * (10001/10000) := by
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

private theorem ternary_budget_loose :
    ((((22/7 : ℝ)/(101/2000))*(10001/10000)^2)^3) < 87^2*32 := by
  norm_num

/-- Under the lower orthogonal-length and determinant conditions, the full
centered ternary theta product is at most 87. -/
theorem ternary_theta_le_87 {α x y z : ℝ} (hα : 101/2000 ≤ α)
    (hx : 4 ≤ x) (hy : 2 ≤ y) (hz : 1 ≤ z) (hp : 32 ≤ x*y*z) :
    thetaFactor (α*x) * thetaFactor (α*y) * thetaFactor (α*z) ≤ 87 := by
  let X := min x 16
  let Y := min y 16
  let Z := min z 16
  have hX : 0 < X := lt_min (by linarith) (by norm_num)
  have hY : 0 < Y := lt_min (by linarith) (by norm_num)
  have hZ : 0 < Z := lt_min (by linarith) (by norm_num)
  have hP : 32 ≤ X*Y*Z := ternary_clipped_product_ge hx hy hz hp
  let K : ℝ := ((22/7)/(101/2000))*(10001/10000)^2
  let T : ℝ := thetaFactor ((101/2000)*X) * thetaFactor ((101/2000)*Y) *
    thetaFactor ((101/2000)*Z)
  have hbx := theta_clipped_sq_budget hX (min_le_right _ _)
  have hby := theta_clipped_sq_budget hY (min_le_right _ _)
  have hbz := theta_clipped_sq_budget hZ (min_le_right _ _)
  have hprod : T^2 * (X*Y*Z) ≤ K^3 := by
    have hh := mul_le_mul (mul_le_mul hbx hby (by positivity) (by positivity)) hbz
      (by positivity) (by positivity)
    convert hh using 1 <;> dsimp [T,K] <;> ring
  have hT : T ≤ 87 := by
    have hsmall : K^3 < 87^2*32 := ternary_budget_loose
    have hh := mul_le_mul_of_nonneg_left hP (sq_nonneg T)
    nlinarith
  have htx : thetaFactor (α*x) ≤ thetaFactor ((101/2000)*X) :=
    thetaFactor_antitone_positive (by positivity)
      (mul_le_mul hα (min_le_left _ _) hX.le (by linarith))
  have hty : thetaFactor (α*y) ≤ thetaFactor ((101/2000)*Y) :=
    thetaFactor_antitone_positive (by positivity)
      (mul_le_mul hα (min_le_left _ _) hY.le (by linarith))
  have htz : thetaFactor (α*z) ≤ thetaFactor ((101/2000)*Z) :=
    thetaFactor_antitone_positive (by positivity)
      (mul_le_mul hα (min_le_left _ _) hZ.le (by linarith))
  exact (mul_le_mul (mul_le_mul htx hty (theta_nonneg _) (theta_nonneg _)) htz
    (theta_nonneg _) (mul_nonneg (theta_nonneg _) (theta_nonneg _))).trans hT

end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.ternary_theta_le_87
