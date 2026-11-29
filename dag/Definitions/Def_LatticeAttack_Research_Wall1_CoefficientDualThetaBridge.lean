import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientGaussianDual
import Definitions.Def_LatticeAttack_Research_Wall1_SixGaussianRelationTheta
import Definitions.Def_LatticeAttack_Research_Wall1_DualSmallDeterminantTheta

/-! The finite Gaussian code duality uses exactly the integer dual theta series. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset PeriodizedGaussianRelation GaussianVectorExpansion
open scoped Classical

/-- Summing periodized weights over the dual code equals the actual integer dual theta series. -/
theorem dual_code_sum_eq_theta
    (p : SlackMomentCertificate.CoefficientEncoding 7 4) {α : ℝ} (hα : 0 < α) :
    (∑ w : Fin 7 → ZMod 3329,
      if (∀ j, ∑ i, w i*p.2 i j = 0) then ∏ i, weight α (w i) else 0) =
      ∑' w : integerDual p, Real.exp (-α * ‖dualLift w.val‖^2) := by
  have H := weighted_vector_sum_eq hα 7
    (fun w : Fin 7 → ZMod 3329 ↦ if (∀ j, ∑ i, w i*p.2 i j = 0) then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, gaussianProduct_eq_exp] at H
  rw [H]
  let S : Set (Fin 7 → ℤ) := {w | ∀ j, ∑ i, (w i : ZMod 3329)*p.2 i j = 0}
  let e : S ≃ integerDual p :=
    { toFun := fun w ↦ ⟨w.val, w.property⟩
      invFun := fun w ↦ ⟨w.val, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  trans ∑' w : S, Real.exp (-α * ∑ i, (w.val i : ℝ)^2)
  · simpa only [Set.indicator, S, Set.mem_setOf_eq] using
      (_root_.tsum_subtype S (fun w ↦ Real.exp (-α * ∑ i, (w i : ℝ)^2))).symm
  · rw [← e.tsum_eq]
    apply tsum_congr
    intro w
    simp [e, dualLift, EuclideanSpace.real_norm_sq_eq]

/-- Exact coefficient code Gaussian sum in terms of the verified integer dual lattice. -/
theorem coefficient_code_eq_dual_theta
    (p : SlackMomentCertificate.CoefficientEncoding 7 4) {β : ℝ} (hβ : 0 < β) :
    (∑ x : Fin 4 → ZMod 3329, ∏ i, weight β (∑ j, p.2 i j*x j)) =
      (Real.sqrt (Real.pi/(β*(3329 : ℝ)^2)))^7 * (3329 : ℝ)^4 *
        ∑' w : integerDual p, Real.exp (-(Real.pi^2/(β*(3329 : ℝ)^2)) * ‖dualLift w.val‖^2) := by
  rw [coefficient_gaussian_duality p.2 hβ, dual_code_sum_eq_theta p (by positivity)]
  norm_num only [Nat.cast_ofNat]

/-- A small-determinant dual triple gives a bound on the original finite code mass. -/
theorem coefficient_code_le_of_small_det
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (hdet : (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det ≤ 13000)
    {β : ℝ} (hβ : 0 < β) (hα : 101/2000 ≤ Real.pi^2/(β*(3329 : ℝ)^2)) :
    (∑ x : Fin 4 → ZMod 3329, ∏ i, weight β (∑ j, p.2 i j*x j)) ≤
      (Real.sqrt (Real.pi/(β*(3329 : ℝ)^2)))^7 * (3329 : ℝ)^4 * 106 := by
  rw [coefficient_code_eq_dual_theta p hβ]
  exact mul_le_mul_of_nonneg_left
    (dual_theta_le_106_of_small_det p hp b hb hi hdet hα).2 (by positivity)

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_code_sum_eq_theta
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.coefficient_code_eq_dual_theta
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.coefficient_code_le_of_small_det
