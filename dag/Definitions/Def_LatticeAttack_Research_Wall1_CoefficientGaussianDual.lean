import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientFourierDual
import Definitions.Def_LatticeAttack_Research_Wall1_GaussianResidueFourier

/-! Gaussian duality for the full finite coefficient code, in arbitrary dimensions. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.PeriodizedGaussianRelation
open Finset FiniteFourierRelation
open scoped Classical
variable {q h r : ℕ} [NeZero q]

/-- Exact Gaussian code duality. The left side is indexed by the r input coordinates;
normalization of selected rows is only needed to identify it with a codeword sum. -/
theorem coefficient_gaussian_duality (c : Fin h → Fin r → ZMod q)
    {β : ℝ} (hβ : 0 < β) :
    (∑ x : Fin r → ZMod q, ∏ i, weight β (∑ j, c i j*x j)) =
      (Real.sqrt (Real.pi/(β*(q : ℝ)^2)))^h * (q : ℝ)^r *
        ∑ w : Fin h → ZMod q,
          if (∀ j, ∑ i, w i*c i j = 0) then
            ∏ i, weight (Real.pi^2/(β*(q : ℝ)^2)) (w i) else 0 := by
  let s := Real.sqrt (Real.pi/(β*(q : ℝ)^2))
  let α := Real.pi^2/(β*(q : ℝ)^2)
  have he (x : Fin r → ZMod q) :
      (∏ i, (weight β (∑ j, c i j*x j) : ℂ)) =
        (s : ℂ)^h * ∏ i, transform (fun t ↦ (weight α t : ℂ)) (∑ j, c i j*x j) := by
    simp_rw [weight_eq_scaled_transform hβ]
    rw [prod_mul_distrib]
    simp only [prod_const, card_univ, Fintype.card_fin, s, α]
  have H : (∑ x : Fin r → ZMod q, ∏ i, (weight β (∑ j, c i j*x j) : ℂ)) =
      (s : ℂ)^h * (q : ℂ)^r * ∑ w : Fin h → ZMod q,
        if (∀ j, ∑ i, w i*c i j = 0) then ∏ i, (weight α (w i) : ℂ) else 0 := by
    simp_rw [he]
    rw [← mul_sum, coefficient_transform_product_sum]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp only [apply_ite, Complex.ofReal_prod, Complex.ofReal_zero]
  simpa only [s, α] using H

end SigabaNeo.Wall1.PeriodizedGaussianRelation
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.coefficient_gaussian_duality
