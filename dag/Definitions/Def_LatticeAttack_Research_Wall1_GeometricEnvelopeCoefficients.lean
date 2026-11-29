import Definitions.Def_LatticeAttack_Research_Wall1_InverseBernoulliMajorant

set_option autoImplicit true

/-! Explicit nonnegative coefficients and exponent monotonicity for geometric majorants. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open Finset PowerSeries

theorem geometric_rescale (ρ : ℝ) : geometric ρ = rescale ρ (mk (1 : ℕ → ℝ)) := by
  ext n
  simp [geometric, coeff_rescale]

theorem geometric_pow_coeff (ρ : ℝ) (m n : ℕ) :
    coeff n (geometric ρ ^ (m+1)) = ((m+n).choose n : ℝ) * ρ^n := by
  have h := congrArg (rescale ρ) (mk_one_pow_eq_mk_choose_add ℝ m)
  rw [map_pow, ← geometric_rescale] at h
  rw [h, coeff_rescale, coeff_mk, Nat.choose_symm_add]
  ring

theorem geometric_pow_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (m n : ℕ) :
    0 ≤ coeff n (geometric ρ ^ m) := by
  cases m with
  | zero => simp only [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ m => rw [geometric_pow_coeff]; positivity

/-- Increasing the exponent preserves every nonnegative geometric coefficient. -/
theorem geometric_pow_mono (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ) (hab : a ≤ b) :
    AbsMajorized (geometric ρ ^ a) (geometric ρ ^ b) := by
  intro n
  rw [abs_of_nonneg (geometric_pow_nonneg ρ hρ a n)]
  cases a with
  | zero =>
    cases n with
    | zero => simp [geometric]
    | succ n => simpa using geometric_pow_nonneg ρ hρ b (n+1)
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [geometric_pow_coeff, geometric_pow_coeff]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ n)
      exact_mod_cast Nat.choose_le_choose n (show a+n ≤ b+n by omega)

/-- Shifting a geometric power has an explicit finite coefficient formula. -/
theorem shifted_geometric_pow_coeff (ρ : ℝ) (d m n : ℕ) :
    coeff n (X^d * geometric ρ ^ (m+1)) =
      if d ≤ n then ((m+(n-d)).choose (n-d) : ℝ) * ρ^(n-d) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs <;> simp_all [geometric_pow_coeff]

/-- A missing-label envelope is bounded by r times the shifted rth geometric power. -/
theorem missingInverseEnvelope_coarse (ρ : ℝ) (hρ : 0 ≤ ρ) (r : ℕ) (hr : 1 ≤ r) :
    AbsMajorized (missingInverseEnvelope ρ r) (C (r : ℝ) * (X * geometric ρ ^ r)) := by
  have hs : AbsMajorized (∑ j ∈ range r, geometric ρ ^ j)
      (C (r : ℝ) * geometric ρ ^ (r-1)) := by
    have h := AbsMajorized.finset_sum (range r) (fun j ↦ geometric ρ ^ j)
      (fun _ ↦ geometric ρ ^ (r-1))
      (fun j hj ↦ geometric_pow_mono ρ hρ j (r-1) (by have := mem_range.mp hj; omega))
    simpa [nsmul_eq_mul] using h
  have hx : AbsMajorized (X : PowerSeries ℝ) X := by
    intro n
    simp only [coeff_X]
    split_ifs <;> norm_num
  have hg : AbsMajorized (geometric ρ) (geometric ρ) := by
    simpa using geometric_pow_mono ρ hρ 1 1 le_rfl
  have hh := (hx.mul hg).mul hs
  have he : geometric ρ * geometric ρ ^ (r-1) = geometric ρ ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  convert hh using 1
  · rfl
  · calc
      _ = C (r : ℝ) * X * (geometric ρ * geometric ρ ^ (r-1)) := by rw [he]; ring
      _ = _ := by ring

end SigabaNeo.Wall1.CoefficientMajorant
#print axioms SigabaNeo.Wall1.CoefficientMajorant.geometric_pow_mono
#print axioms SigabaNeo.Wall1.CoefficientMajorant.shifted_geometric_pow_coeff

#print axioms SigabaNeo.Wall1.CoefficientMajorant.missingInverseEnvelope_coarse
