import Definitions.Def_LatticeAttack_Research_Wall1_CubicDefectMajorant

set_option autoImplicit true

/-! Explicit uniform coefficient envelopes for the cubic log-defect recurrence. -/
noncomputable section
namespace SigabaNeo.Wall1.CubicLogDefect
open PowerSeries

def sourceEnvelope (ρ : ℝ) (n : ℕ) : ℝ :=
  if n = 2 then 3 else if n = 3 then 6*ρ else if n = 4 then 3*ρ^2 else 0

theorem sourceEnvelope_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ sourceEnvelope ρ n := by
  unfold sourceEnvelope
  split_ifs <;> positivity

theorem source_coeff_le_uniform (a b d ρ : ℝ) (_hρ : 0 ≤ ρ)
    (ha : |a| ≤ 3*ρ) (hb : |b| ≤ 3*ρ^2) (n : ℕ) :
    |coeff n (C d * X^2 * (C 3 + C (2*a)*X + C b * X^2))| ≤
      |d| * sourceEnvelope ρ n := by
  rw [source_coefficient]
  unfold sourceEnvelope
  split_ifs
  · simp [abs_mul, mul_comm]
  · simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h := mul_le_mul_of_nonneg_right ha (abs_nonneg d)
    nlinarith
  · simp only [abs_mul]
    have h := mul_le_mul_of_nonneg_right hb (abs_nonneg d)
    nlinarith
  · simp

def denominatorEnvelope (ρ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then 6*ρ else if n = 2 then 15*ρ^2 else
  if n = 3 then 20*ρ^3+ρ^2 else if n = 4 then 15*ρ^4+3*ρ^3 else
  if n = 5 then 6*ρ^5+3*ρ^4 else if n = 6 then ρ^6+ρ^5 else 0

theorem denominatorEnvelope_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ denominatorEnvelope ρ n := by
  unfold denominatorEnvelope
  split_ifs <;> positivity

theorem denominator_coefficient (a b c d : ℝ) (n : ℕ) :
    coeff n (baseline a b c * perturbed a b c d) =
      if n = 0 then 1 else if n = 1 then 2*a else if n = 2 then a^2+2*b else
      if n = 3 then 2*c+d+2*a*b else if n = 4 then b^2+a*(2*c+d) else
      if n = 5 then b*(2*c+d) else if n = 6 then c*(c+d) else 0 := by
  rw [denominator_expansion]
  simp only [← smul_eq_C_mul]
  simp only [map_add, map_smul, smul_eq_mul, coeff_X_pow, coeff_X, coeff_one]
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;>
    by_cases h3 : n = 3 <;> by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
    by_cases h6 : n = 6 <;> simp_all

theorem denominator_coeff_le_uniform (a b c d ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : |a| ≤ 3*ρ) (hb : |b| ≤ 3*ρ^2) (hc : |c| ≤ ρ^3) (hd : |d| ≤ ρ^2)
    (n : ℕ) : |coeff n (baseline a b c * perturbed a b c d)| ≤ denominatorEnvelope ρ n := by
  have hcd : |2*c+d| ≤ 2*ρ^3+ρ^2 := by
    calc
      _ ≤ |2*c|+|d| := abs_add_le _ _
      _ = 2*|c|+|d| := by simp [abs_mul]
      _ ≤ _ := by gcongr
  rw [denominator_coefficient]
  unfold denominatorEnvelope
  split_ifs
  · norm_num
  · simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  · calc
      _ ≤ |a^2|+|2*b| := abs_add_le _ _
      _ = |a|^2+2*|b| := by simp [abs_mul, abs_pow]
      _ ≤ (3*ρ)^2+2*(3*ρ^2) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ |2*c+d|+|2*a*b| := abs_add_le _ _
      _ = |2*c+d|+2*|a| * |b| := by simp [abs_mul]
      _ ≤ (2*ρ^3+ρ^2)+2*(3*ρ)*(3*ρ^2) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ |b^2|+|a*(2*c+d)| := abs_add_le _ _
      _ = |b|^2+|a| * |2*c+d| := by simp [abs_mul, abs_pow]
      _ ≤ (3*ρ^2)^2+(3*ρ)*(2*ρ^3+ρ^2) := by gcongr
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ (3*ρ^2)*(2*ρ^3+ρ^2) := by gcongr
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ |c| * (|c|+|d|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ ρ^3*(ρ^3+ρ^2) := by gcongr
      _ = _ := by ring
  · simp

theorem logDefect_uniform_factorial_bound (a b c d ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : |a| ≤ 3*ρ) (hb : |b| ≤ 3*ρ^2) (hc : |c| ≤ ρ^3) (hd : |d| ≤ ρ^2)
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (hrec : ∀ n, sourceEnvelope ρ n +
      ∑ i ∈ Finset.range n, M i * denominatorEnvelope ρ (n-i) ≤ M n) (n : ℕ) :
    |((n+1).factorial : ℝ) * coeff (n+1) (logDefect a b c d)| ≤
      (n.factorial : ℝ) * (|d| * M n) :=
  logDefect_factorial_majorant a b c d |d| (abs_nonneg _)
    (denominatorEnvelope ρ) (sourceEnvelope ρ) M hM
    (denominator_coeff_le_uniform a b c d ρ hρ ha hb hc hd)
    (source_coeff_le_uniform a b d ρ hρ ha hb) hrec n

end SigabaNeo.Wall1.CubicLogDefect
#print axioms SigabaNeo.Wall1.CubicLogDefect.source_coeff_le_uniform
#print axioms SigabaNeo.Wall1.CubicLogDefect.denominator_coefficient
#print axioms SigabaNeo.Wall1.CubicLogDefect.denominator_coeff_le_uniform
#print axioms SigabaNeo.Wall1.CubicLogDefect.logDefect_uniform_factorial_bound
