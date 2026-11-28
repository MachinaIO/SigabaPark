import Definitions.Def_LatticeAttack_Research_Wall1_AggregateCoefficientMajorant

set_option autoImplicit true

/-! Absolute coefficient mass bounds for derivatives and varying products. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open PowerSeries Finset

theorem AbsMajorized.derivative {F H : PowerSeries ℝ} (h : AbsMajorized F H) :
    AbsMajorized (derivative F) (PowerSeries.derivative H) := by
  intro n
  simp only [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n+1)]
  exact mul_le_mul_of_nonneg_right (h (n+1)) (by positivity)

namespace AggregateMajorized
variable {α : Type*} {S : Finset α} {F G : α → PowerSeries ℝ} {H K : PowerSeries ℝ}

theorem derivative (h : AggregateMajorized S F H) :
    AggregateMajorized S (fun s ↦ PowerSeries.derivative (F s)) (PowerSeries.derivative H) := by
  intro n
  simp only [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n+1)]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h (n+1)) (by positivity)

/-- The varying second factor needs a uniform coefficient majorant, not independence. -/
theorem mul_uniform (hF : AggregateMajorized S F H)
    (hG : ∀ s ∈ S, AbsMajorized (G s) K) (hK : ∀ n, 0 ≤ coeff n K) :
    AggregateMajorized S (fun s ↦ F s * G s) (H*K) := by
  intro n
  simp only [coeff_mul]
  calc
    _ ≤ ∑ s ∈ S, ∑ ij ∈ antidiagonal n,
        |coeff ij.1 (F s)| * coeff ij.2 K := by
      apply sum_le_sum
      intro s hs
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro ij _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hG s hs ij.2) (abs_nonneg _)
    _ = ∑ ij ∈ antidiagonal n, (∑ s ∈ S, |coeff ij.1 (F s)|) * coeff ij.2 K := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ij _
      exact (sum_mul ..).symm
    _ ≤ _ := sum_le_sum (fun ij _ ↦ mul_le_mul_of_nonneg_right (hF ij.1) (hK ij.2))

/-- Cancellation in the source is retained before taking its coefficient mass. -/
theorem derivative_source (hF : AggregateMajorized S F H)
    (hG : ∀ s ∈ S, AbsMajorized (G s) K) (hK : ∀ n, 0 ≤ coeff n K) :
    AggregateMajorized S
      (fun s ↦ PowerSeries.derivative (F s) * G s - PowerSeries.derivative (G s) * F s)
      (PowerSeries.derivative H * K + H * PowerSeries.derivative K) := by
  have hKd (n : ℕ) : 0 ≤ coeff n (PowerSeries.derivative K) := by
    rw [coeff_derivative]
    exact mul_nonneg (hK _) (by positivity)
  have h := (hF.derivative.mul_uniform hG hK).sub
    (hF.mul_uniform (fun s hs ↦ (hG s hs).derivative) hKd)
  simpa only [mul_comm (PowerSeries.derivative (G _))] using h

end AggregateMajorized
end SigabaNeo.Wall1.CoefficientMajorant
#print axioms SigabaNeo.Wall1.CoefficientMajorant.AggregateMajorized.derivative_source
