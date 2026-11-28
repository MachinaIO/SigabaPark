import Definitions.Def_LatticeAttack_Research_Wall1_CubicLogDefect

set_option autoImplicit true

/-! A finite recurrence certificate bounds all cubic log-defect coefficients. -/
noncomputable section
namespace SigabaNeo.Wall1.CubicLogDefect
open Finset PowerSeries

/-- Bounds on the source and denominator coefficients propagate through the
triangular recurrence. No numerical source bound is assumed implicitly. -/
theorem logDefect_majorant (a b c d : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (H S M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hden : ∀ j, |coeff j (baseline a b c * perturbed a b c d)| ≤ H j)
    (hsrc : ∀ n, |coeff n (C d * X^2 * (C 3 + C (2*a)*X + C b * X^2))| ≤ D * S n)
    (hrec : ∀ n, S n + ∑ i ∈ range n, M i * H (n-i) ≤ M n) :
    ∀ n : ℕ, |(n+1 : ℝ) * coeff (n+1) (logDefect a b c d)| ≤ D * M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [logDefect_coefficient_recurrence]
    apply (abs_sub _ _).trans
    apply (add_le_add (hsrc n) (abs_sum_le_sum_abs _ _)).trans
    have hsum : (∑ i ∈ range n,
        |((i+1 : ℝ) * coeff (i+1) (logDefect a b c d)) *
          coeff (n-i) (baseline a b c * perturbed a b c d)|) ≤
        D * ∑ i ∈ range n, M i * H (n-i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      have h := mul_le_mul (ih i (mem_range.mp hi)) (hden (n-i))
        (abs_nonneg _) (mul_nonneg hD (hM i))
      simpa only [mul_assoc] using h
    calc
      _ ≤ D*S n + D * ∑ i ∈ range n, M i * H (n-i) := add_le_add le_rfl hsum
      _ = D * (S n + ∑ i ∈ range n, M i * H (n-i)) := by ring
      _ ≤ D * M n := mul_le_mul_of_nonneg_left (hrec n) hD

theorem logDefect_factorial_majorant (a b c d : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (H S M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hden : ∀ j, |coeff j (baseline a b c * perturbed a b c d)| ≤ H j)
    (hsrc : ∀ n, |coeff n (C d * X^2 * (C 3 + C (2*a)*X + C b * X^2))| ≤ D * S n)
    (hrec : ∀ n, S n + ∑ i ∈ range n, M i * H (n-i) ≤ M n) (n : ℕ) :
    |((n+1).factorial : ℝ) * coeff (n+1) (logDefect a b c d)| ≤
      (n.factorial : ℝ) * (D * M n) := by
  have h := logDefect_majorant a b c d D hD H S M hM hden hsrc hrec n
  have he : ((n+1).factorial : ℝ) * coeff (n+1) (logDefect a b c d) =
      (n.factorial : ℝ) * ((n+1 : ℝ) * coeff (n+1) (logDefect a b c d)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n.factorial : ℝ) from Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem denominator_expansion (a b c d : ℝ) :
    baseline a b c * perturbed a b c d =
      1 + C (2*a)*X + C (a^2+2*b)*X^2 + C (2*c+d+2*a*b)*X^3 +
        C (b^2+a*(2*c+d))*X^4 + C (b*(2*c+d))*X^5 + C (c*(c+d))*X^6 := by
  simp only [baseline, perturbed, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem source_coefficient (a b d : ℝ) (n : ℕ) :
    coeff n (C d * X^2 * (C 3 + C (2*a)*X + C b * X^2)) =
      if n = 2 then 3*d else if n = 3 then 2*a*d else if n = 4 then b*d else 0 := by
  have he : C d * X^2 * (C 3 + C (2*a)*X + C b * X^2) =
      C (3*d)*X^2 + C (2*a*d)*X^3 + C (b*d)*X^4 := by
    simp only [map_mul]
    ring
  rw [he]
  simp only [map_add, coeff_C_mul, coeff_X_pow]
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;> by_cases h4 : n = 4 <;>
    simp_all

end SigabaNeo.Wall1.CubicLogDefect
#print axioms SigabaNeo.Wall1.CubicLogDefect.logDefect_majorant
#print axioms SigabaNeo.Wall1.CubicLogDefect.source_coefficient
#print axioms SigabaNeo.Wall1.CubicLogDefect.logDefect_factorial_majorant
