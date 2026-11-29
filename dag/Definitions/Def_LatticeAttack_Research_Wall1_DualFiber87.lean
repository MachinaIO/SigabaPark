import Definitions.Def_LatticeAttack_Research_Wall1_DualFiberCoordinates
import Definitions.Def_LatticeAttack_Research_Wall1_TernaryTheta87

set_option autoImplicit true

/-! Numeric fiber bound under a verified orthogonal profile. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule Module
open scoped Classical

/-- Once a full-fiber basis has the stated profile, its finite Gaussian mass is
at most 87 times the distinct residual-image mass. -/
theorem dual_gaussian_le_87_image
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (a : Basis (Fin 3) ℤ (dualFiberLattice p b))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {u : ℝ} (hu : 101/2000 ≤ u)
    (t : Fin 3 → EuclideanSpace ℝ (Fin 7))
    (pos : ∀ i, 0 < ‖t i‖)
    (diag : ∀ i, inner ℝ (t i) (a i).val = ‖t i‖^2)
    (orth : ∀ i j, i < j → inner ℝ (t j) (a i).val = 0)
    (h0 : 4 ≤ ‖t 0‖^2) (h1 : 2 ≤ ‖t 1‖^2) (h2 : 1 ≤ ‖t 2‖^2)
    (hdet : 32 ≤ ‖t 0‖^2 * ‖t 1‖^2 * ‖t 2‖^2) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤
      87 * ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) := by
  have hprofile : (∏ i, thetaFactor (u * ‖t i‖^2)) ≤ 87 := by
    simpa [Fin.prod_univ_succ, mul_assoc] using ternary_theta_le_87 hu h0 h1 h2 hdet
  exact (dual_gaussian_le_full_fiber_profile p b a F hF (by linarith) t pos diag orth).trans
    (mul_le_mul_of_nonneg_right hprofile (sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le)))

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_87_image
