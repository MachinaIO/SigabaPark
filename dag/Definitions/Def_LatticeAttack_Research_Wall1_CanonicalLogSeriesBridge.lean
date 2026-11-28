import Definitions.Def_LatticeAttack_Research_Wall1_FormalCumulantBridge

set_option autoImplicit true

/-! The coefficient recurrence is the formal logarithm of every normalized series. -/
noncomputable section
namespace SigabaNeo.Wall1.ExponentialCoefficientRecurrence
open PowerSeries

/-- The canonical logarithmic recurrence reconstructs the formal series logarithm. -/
theorem logOf_mk_eq (d : ℕ → ℝ) (hd : d 0 = 1) :
    logOf (mk d) = mk (logarithmicCoefficient d) := by
  have hc : constantCoeff (mk d) = 1 := by simpa using hd
  have hn : mk d ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    rw [hc, map_zero] at h
    exact one_ne_zero h
  apply derivative.ext
  · apply mul_right_cancel₀ hn
    exact (derivative_logOf_mul _ hc).trans (logarithmicCoefficient_derivative_mul d hd).symm
  · rw [constantCoeff_logOf hc, logarithmicCoefficient_constantCoeff]

/-- Extracting coefficients commutes with the normalized logarithmic recurrence. -/
theorem coeff_logOf_eq (F : PowerSeries ℝ) (hF : constantCoeff F = 1) (n : ℕ) :
    coeff n (logOf F) = logarithmicCoefficient (fun j ↦ coeff j F) n := by
  have hd : (fun j ↦ coeff j F) 0 = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hF
  have h := logOf_mk_eq (fun j ↦ coeff j F) hd
  have he : mk (fun j ↦ coeff j F) = F := by ext j; simp
  rw [he] at h
  rw [h, coeff_mk]

end SigabaNeo.Wall1.ExponentialCoefficientRecurrence
#print axioms SigabaNeo.Wall1.ExponentialCoefficientRecurrence.coeff_logOf_eq
