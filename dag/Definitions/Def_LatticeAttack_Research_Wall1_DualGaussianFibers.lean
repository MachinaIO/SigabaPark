import Definitions.Def_LatticeAttack_Research_Wall1_DualProjectedPacking
import Definitions.Def_LatticeAttack_Research_Wall1_FiniteAffineThetaProfile

set_option autoImplicit true

/-! Exact finite Gaussian decomposition over projected fibers. -/
noncomputable section
namespace SigabaNeo.Wall1
open Finset Submodule
open scoped Classical

namespace DualMinorDivisibility

/-- Component of an integer dual vector inside the chosen three-dimensional span. -/
def dualParallel (b : Fin 3 → Fin 7 → ℤ) (w : Fin 7 → ℤ) :
    EuclideanSpace ℝ (Fin 7) :=
  (span ℝ (Set.range (fun j ↦ dualLift (b j)))).starProjection (dualLift w)

/-- Gaussian weight factors exactly into parallel and perpendicular components. -/
theorem dual_gaussian_factor (b : Fin 3 → Fin 7 → ℤ) (w : Fin 7 → ℤ) (u : ℝ) :
    Real.exp (-u * ‖dualLift w‖^2) =
      Real.exp (-u * ‖dualResidual b w‖^2) * Real.exp (-u * ‖dualParallel b w‖^2) := by
  let S := span ℝ (Set.range (fun j ↦ dualLift (b j)))
  have h := S.norm_sq_eq_add_norm_sq_starProjection (dualLift w)
  have he : ‖dualLift w‖^2 = ‖dualParallel b w‖^2 + ‖dualResidual b w‖^2 := by
    simpa [dualParallel, dualResidual, S, Submodule.starProjection_orthogonal] using h
  rw [he, mul_add, Real.exp_add, mul_comm]

/-- Finite Gaussian mass decomposes over distinct residual points, retaining every
original vector in the corresponding fiber. -/
theorem dual_gaussian_fiber_sum (b : Fin 3 → Fin 7 → ℤ)
    (F : Finset (Fin 7 → ℤ)) (u : ℝ) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) =
      ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) *
        ∑ w ∈ F.filter (fun w ↦ dualResidual b w = z),
          Real.exp (-u * ‖dualParallel b w‖^2) := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (fun w hw ↦ mem_image_of_mem (dualResidual b) hw)
    (fun w ↦ Real.exp (-u * ‖dualLift w‖^2))]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [dual_gaussian_factor, (mem_filter.mp hw).2]

/-- A verified uniform fiber bound multiplies the distinct-image Gaussian sum.
This statement does not assert the fiber bound itself. -/
theorem dual_gaussian_le_fiber_bound (b : Fin 3 → Fin 7 → ℤ)
    (F : Finset (Fin 7 → ℤ)) (u B : ℝ)
    (hf : ∀ z ∈ F.image (dualResidual b),
      (∑ w ∈ F.filter (fun w ↦ dualResidual b w = z),
        Real.exp (-u * ‖dualParallel b w‖^2)) ≤ B) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤
      B * ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) := by
  rw [dual_gaussian_fiber_sum, mul_sum]
  apply sum_le_sum
  intro z hz
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hf z hz) (Real.exp_pos _).le

/-- Explicit affine lattice encodings of each fiber supply its theta bound. -/
theorem dual_gaussian_le_fiber_profile
    (b : Fin 3 → Fin 7 → ℤ) (F : Finset (Fin 7 → ℤ))
    {u : ℝ} (hu : 0 < u)
    (a t : Fin 3 → EuclideanSpace ℝ (Fin 7))
    (pos : ∀ i, 0 < ‖t i‖)
    (diag : ∀ i, inner ℝ (t i) (a i) = ‖t i‖^2)
    (orth : ∀ i j, i < j → inner ℝ (t j) (a i) = 0)
    (encode : ∀ z ∈ F.image (dualResidual b),
      ∃ v : EuclideanSpace ℝ (Fin 7),
      ∃ e : ↥(F.filter (fun w ↦ dualResidual b w = z)) → (Fin 3 → ℤ),
        Function.Injective e ∧ ∀ w,
          dualParallel b w.val = v + ∑ i, (e w i : ℝ) • a i) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤
      (∏ i, thetaFactor (u * ‖t i‖^2)) *
        ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) := by
  apply dual_gaussian_le_fiber_bound
  intro z hz
  obtain ⟨v,e,he,hev⟩ := encode z hz
  have h := finite_affineThetaProfile hu a t pos diag orth v e he
  simp_rw [← hev] at h
  rw [← Finset.sum_coe_sort (F.filter (fun w ↦ dualResidual b w = z))]
  exact h

end DualMinorDivisibility
end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.finite_affineThetaProfile
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_fiber_sum
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_fiber_bound

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_fiber_profile
