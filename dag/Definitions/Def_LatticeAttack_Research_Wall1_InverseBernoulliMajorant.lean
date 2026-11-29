import Definitions.Def_LatticeAttack_Research_Wall1_BernoulliCoefficientMajorant
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit true

/-! Inverse-factor majorants retaining the marginal probability of each missing label. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open Finset PowerSeries

def geometric (ρ : ℝ) : PowerSeries ℝ := mk (fun n ↦ ρ^n)

def missingInverseEnvelope (ρ : ℝ) (r : ℕ) : PowerSeries ℝ :=
  X * geometric ρ * ∑ j ∈ range r, geometric ρ ^ j

theorem inverse_bernoulli_eq (p : ℝ) :
    (1 + C p * X)⁻¹ = geometric (-p) := by
  apply (inv_eq_iff_mul_eq_one (by simp)).mpr
  have h := congrArg (rescale (-p)) (mk_one_mul_one_sub_eq_one ℝ)
  simpa [geometric, rescale_mk, map_sub, rescale_X, sub_neg_eq_add] using h

theorem inverse_bernoulli (p ρ : ℝ) (hp : |p| ≤ ρ) :
    AbsMajorized ((1 + C p * X)⁻¹) (geometric ρ) := by
  intro n
  rw [inverse_bernoulli_eq]
  simp only [geometric, coeff_mk, abs_pow, abs_neg]
  exact pow_le_pow_left₀ (abs_nonneg p) hp n

theorem AbsMajorized.finset_sum {ι : Type*} (S : Finset ι)
    (F H : ι → PowerSeries ℝ) (h : ∀ i ∈ S, AbsMajorized (F i) (H i)) :
    AbsMajorized (∑ i ∈ S, F i) (∑ i ∈ S, H i) := by
  intro n
  simp only [map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ h i hi n)

theorem scalar_X_majorized (p : ℝ) : AbsMajorized (-C p * X) (C |p| * X) := by
  intro n
  simp only [neg_mul, map_neg, abs_neg, coeff_C_mul, coeff_X, abs_mul]
  split_ifs <;> simp

/-- The missing-label factor retains an explicit |p|, even after taking coefficientwise bounds. -/
theorem inverse_power_sub_one (p ρ : ℝ) (hp : |p| ≤ ρ) (r : ℕ) :
    AbsMajorized (((1 + C p * X)⁻¹)^r - 1) (C |p| * missingInverseEnvelope ρ r) := by
  let F : PowerSeries ℝ := (1 + C p * X)⁻¹
  have hF : AbsMajorized F (geometric ρ) := inverse_bernoulli p ρ hp
  have hi : (1 + C p * X) * F = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hd : F - 1 = (-C p * X) * F := by
    calc
      _ = F - (1 + C p * X) * F := by rw [hi]
      _ = _ := by ring
  have he : F^r - 1 = ((-C p * X) * F) * ∑ j ∈ range r, F^j := by
    rw [← geom_sum_mul F r, hd, mul_comm]
  change AbsMajorized (F^r - 1) _
  rw [he]
  have hh := ((scalar_X_majorized p).mul hF).mul
    (AbsMajorized.finset_sum (range r) _ _ (fun j _ ↦ hF.pow j))
  convert hh using 1 <;> simp only [missingInverseEnvelope] <;> ring

end SigabaNeo.Wall1.CoefficientMajorant
#print axioms SigabaNeo.Wall1.CoefficientMajorant.inverse_power_sub_one
