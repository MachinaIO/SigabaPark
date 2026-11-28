import Definitions.Def_LatticeAttack_Research_Wall1_FourLogRecurrence

set_option autoImplicit true

/-! Coefficient recurrence for a difference of normalized formal logarithms. -/
noncomputable section
namespace SigabaNeo.Wall1.LogRatioRecurrence
open PowerSeries ExponentialCoefficientRecurrence

def correction (U V : PowerSeries ℝ) := logOf U - logOf V

def source (U V : PowerSeries ℝ) := derivative U * V - derivative V * U

theorem derivative_identity (U V : PowerSeries ℝ)
    (hU : constantCoeff U = 1) (hV : constantCoeff V = 1) :
    derivative (correction U V) * (U * V) = source U V := by
  unfold correction source
  rw [map_sub]
  calc
    _ = (derivative (logOf U) * U) * V -
        (derivative (logOf V) * V) * U := by ring
    _ = _ := by rw [derivative_logOf_mul U hU, derivative_logOf_mul V hV]

theorem coefficient_recurrence (U V : PowerSeries ℝ)
    (hU : constantCoeff U = 1) (hV : constantCoeff V = 1) (n : ℕ) :
    (n + 1 : ℝ) * coeff (n + 1) (correction U V) = coeff n (source U V) -
      ∑ i ∈ Finset.range n,
        ((i + 1 : ℝ) * coeff (i + 1) (correction U V)) * coeff (n - i) (U * V) := by
  have h := congrArg (coeff n) (derivative_identity U V hU hV)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at h
  simp only [coeff_derivative, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_mul, hU, hV, mul_one] at h
  simp_rw [mul_comm (coeff _ (correction U V))] at h
  linarith

/-- Exposes the cancellation before any coefficientwise absolute-value estimate. -/
theorem source_eq_defect (U V : PowerSeries ℝ) :
    source U V = derivative (U - V) * V - derivative V * (U - V) := by
  unfold source
  rw [map_sub]
  ring

end SigabaNeo.Wall1.LogRatioRecurrence
#print axioms SigabaNeo.Wall1.LogRatioRecurrence.coefficient_recurrence
