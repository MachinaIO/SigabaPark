import Definitions.Def_LatticeAttack_Research_Wall1_CubicUniformCoefficients

set_option autoImplicit true

/-! A constructed, nonnegative all-order comparison sequence for cubic defects. -/
noncomputable section
namespace SigabaNeo.Wall1.CubicLogDefect
open Finset PowerSeries

def recurrenceEnvelope (ρ : ℝ) (n : ℕ) : ℝ :=
  sourceEnvelope ρ n + ∑ i : Fin n,
    recurrenceEnvelope ρ i.val * denominatorEnvelope ρ (n-i.val)
termination_by n

theorem recurrenceEnvelope_eq (ρ : ℝ) (n : ℕ) :
    recurrenceEnvelope ρ n = sourceEnvelope ρ n +
      ∑ i ∈ range n, recurrenceEnvelope ρ i * denominatorEnvelope ρ (n-i) := by
  rw [recurrenceEnvelope]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ recurrenceEnvelope ρ i * denominatorEnvelope ρ (n-i)) n

theorem recurrenceEnvelope_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ recurrenceEnvelope ρ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recurrenceEnvelope_eq]
    apply add_nonneg (sourceEnvelope_nonneg ρ hρ n)
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (ih i (mem_range.mp hi)) (denominatorEnvelope_nonneg ρ hρ (n-i))

theorem logDefect_recurrence_bound (a b c d ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : |a| ≤ 3*ρ) (hb : |b| ≤ 3*ρ^2) (hc : |c| ≤ ρ^3) (hd : |d| ≤ ρ^2)
    (n : ℕ) :
    |((n+1).factorial : ℝ) * coeff (n+1) (logDefect a b c d)| ≤
      (n.factorial : ℝ) * (|d| * recurrenceEnvelope ρ n) := by
  apply logDefect_uniform_factorial_bound a b c d ρ hρ ha hb hc hd
    (recurrenceEnvelope ρ) (recurrenceEnvelope_nonneg ρ hρ)
  intro m
  exact (recurrenceEnvelope_eq ρ m).symm.le

theorem bernoulli_logDefect_recurrence_bound (p q r d ρ : ℝ) (hρ : 0 ≤ ρ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpρ : p ≤ ρ) (hqρ : q ≤ ρ) (hrρ : r ≤ ρ) (hd : |d| ≤ ρ^2) (n : ℕ) :
    |((n+1).factorial : ℝ) * coeff (n+1)
      (logDefect (p+q+r) (p*q+p*r+q*r) (p*q*r) d)| ≤
      (n.factorial : ℝ) * (|d| * recurrenceEnvelope ρ n) := by
  have hpq : p*q ≤ ρ^2 := by simpa [pow_two] using mul_le_mul hpρ hqρ hq hρ
  have hpr : p*r ≤ ρ^2 := by simpa [pow_two] using mul_le_mul hpρ hrρ hr hρ
  have hqr : q*r ≤ ρ^2 := by simpa [pow_two] using mul_le_mul hqρ hrρ hr hρ
  apply logDefect_recurrence_bound _ _ _ d ρ hρ _ _ _ hd n
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hpq hrρ hr (sq_nonneg ρ)
    simpa [pow_succ] using h

end SigabaNeo.Wall1.CubicLogDefect
#print axioms SigabaNeo.Wall1.CubicLogDefect.recurrenceEnvelope_nonneg
#print axioms SigabaNeo.Wall1.CubicLogDefect.logDefect_recurrence_bound
#print axioms SigabaNeo.Wall1.CubicLogDefect.bernoulli_logDefect_recurrence_bound
