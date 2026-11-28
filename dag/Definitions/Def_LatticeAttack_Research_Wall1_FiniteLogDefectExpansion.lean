import Definitions.Def_LatticeAttack_Research_Wall1_FormalLogAdditivity
import Definitions.Def_LatticeAttack_Research_Wall1_MissingLabelCancellation

set_option autoImplicit true

/-! Finite coefficient expansion of a formal logarithm around a normalized baseline. -/
noncomputable section
namespace SigabaNeo.Wall1.FiniteLogDefectExpansion
open Finset PowerSeries ExponentialCoefficientRecurrence

/-- A defect vanishing through degree d-1 has no rth-power coefficient below d*r. -/
theorem coeff_pow_zero_of_degree (Z : PowerSeries ℝ) (d r n : ℕ)
    (hZ : (X : PowerSeries ℝ)^d ∣ Z) (hn : n < d*r) : coeff n (Z^r) = 0 := by
  have h := pow_dvd_pow_of_dvd hZ r
  rw [← pow_mul] at h
  exact (X_pow_dvd_iff.mp h) n hn

/-- The logarithm substitution becomes a finite sum once its defect has positive degree. -/
theorem coeff_log_one_add_truncated (Z : PowerSeries ℝ) (d N n : ℕ)
    (hZ : (X : PowerSeries ℝ)^d ∣ Z) (hd : 0 < d) (hn : n < d*N) :
    coeff n (logOf (1 + Z)) =
      ∑ r ∈ range N, coeff r (PowerSeries.log ℝ) * coeff n (Z^r) := by
  have h0 : constantCoeff Z = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using (X_pow_dvd_iff.mp hZ) 0 hd
  rw [logOf_eq, add_sub_cancel_left,
    coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  by_contra hnr
  have hNr : N ≤ r := by simpa only [mem_coe, mem_range, not_lt] using hnr
  have hz := coeff_pow_zero_of_degree Z d r n hZ
    (lt_of_lt_of_le hn (Nat.mul_le_mul_left d hNr))
  exact hr (by simp [hz])

/-- An exact baseline factorization separates the logarithmic defect. -/
theorem log_baseline_add_defect (B D : PowerSeries ℝ)
    (hB : constantCoeff B = 1) (hD : constantCoeff D = 0) :
    logOf (B + D) - logOf B = logOf (1 + D * B⁻¹) := by
  have hb : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by rw [hB]; norm_num)
  have hf : B + D = B * (1 + D * B⁻¹) := by
    calc
      _ = B + D * (B * B⁻¹) := by rw [hb]; ring
      _ = _ := by ring
  rw [hf, logOf_mul_normalized _ _ hB (by simp [hD]), add_sub_cancel_left]

/-- For cubic defects, the actual logarithmic difference through degree 24 uses only r<9. -/
theorem coeff_baseline_cubic_defect (B D : PowerSeries ℝ)
    (hB : constantCoeff B = 1) (hD : (X : PowerSeries ℝ)^3 ∣ D)
    (n : ℕ) (hn : n ≤ 24) :
    coeff n (logOf (B + D) - logOf B) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) * coeff n ((D * B⁻¹)^r) := by
  have h0 : constantCoeff D = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using
      (X_pow_dvd_iff.mp hD) 0 (by omega)
  rw [log_baseline_add_defect B D hB h0]
  apply coeff_log_one_add_truncated (D * B⁻¹) 3 9 n
  · exact dvd_mul_of_dvd_left hD _
  · omega
  · omega

end SigabaNeo.Wall1.FiniteLogDefectExpansion
#print axioms SigabaNeo.Wall1.FiniteLogDefectExpansion.coeff_baseline_cubic_defect
