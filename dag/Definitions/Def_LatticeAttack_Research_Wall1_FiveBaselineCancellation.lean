import Definitions.Def_LatticeAttack_Research_Wall1_FiveDefectTupleExpansion

set_option autoImplicit true

/-! The actual Bernoulli baseline inverse factors support-by-support. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries MissingLabelCancellation
open scoped Classical

theorem baseline_inverse_power (p : Fin 5 → ℝ) (S : Finset (Fin 5)) (r : ℕ) :
    ((baseline p S)⁻¹)^r = ∏ i ∈ S, ((1 + C (p i) * X)⁻¹)^r := by
  rw [prod_pow]
  congr 1
  apply (inv_eq_iff_mul_eq_one (by rw [baseline_constant]; norm_num)).mpr
  unfold baseline
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  exact PowerSeries.inv_mul_cancel _ (by simp)

/-- This is the missing-label cancellation for each fixed defect tuple's denominator. -/
theorem baseline_missing_label_cancellation (p : Fin 5 → ℝ)
    (U S : Finset (Fin 5)) (hUS : Disjoint U S) (r : ℕ) :
    (∑ A ∈ S.powerset, (-1 : PowerSeries ℝ)^(S.card-A.card) *
      ((baseline p (U ∪ A))⁻¹)^r) =
      (∏ i ∈ U, ((1 + C (p i) * X)⁻¹)^r) *
        ∏ i ∈ S, (((1 + C (p i) * X)⁻¹)^r - 1) := by
  simp_rw [baseline_inverse_power]
  exact mandatory_optional_product U S hUS _

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.baseline_missing_label_cancellation
