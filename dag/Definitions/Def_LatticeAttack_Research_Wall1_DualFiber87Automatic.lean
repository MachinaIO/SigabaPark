import Definitions.Def_LatticeAttack_Research_Wall1_ReducedDualTheta
import Definitions.Def_LatticeAttack_Research_Wall1_DualFiberCoordinates
import Definitions.Def_LatticeAttack_Research_Wall1_DualGaussianCombined

set_option autoImplicit true

/-! The full-fiber Gaussian bound with the basis and orthogonal profile constructed. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule Module InnerProductSpace
open SigabaNeo.LLL.Algorithm

/-- For an independent dual triple, the full fiber contributes at most 87,
without a supplied basis or orthogonal profile. -/
theorem dual_gaussian_le_87_image_automatic
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {u : ℝ} (hu : 101/2000 ≤ u) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤
      87 * ∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2) := by
  obtain ⟨C,_,hs,hli,hbound⟩ := exists_reduced_dual_theta p hp b hb hi
  let a : Basis (Fin 3) ℤ (dualFiberLattice p b) :=
    (Basis.span (hli.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hs)
  have ha (i : Fin 3) : (a i).val = realRows C i := by
    simp [a]
  let t := gramSchmidt ℝ (realRows C)
  have hpos (i : Fin 3) : 0 < ‖t i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)
  have hdiag (i : Fin 3) : inner ℝ (t i) (a i).val = ‖t i‖^2 := by
    rw [ha]
    dsimp [t]
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ (realRows C) i]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
    apply Finset.sum_eq_zero
    intro j hj
    simp [real_inner_smul_right,
      gramSchmidt_orthogonal ℝ (realRows C) (Finset.mem_Iio.mp hj).ne']
  have horth (i j : Fin 3) (hij : i < j) : inner ℝ (t j) (a i).val = 0 := by
    rw [ha]
    exact gramSchmidt_inv_triangular ℝ (realRows C) hij
  have hprofile : (∏ i, thetaFactor (u * ‖t i‖^2)) ≤ 87 := by
    simpa [t, Fin.prod_univ_succ, mul_assoc] using hbound u hu
  exact (dual_gaussian_le_full_fiber_profile p b a F hF (by linarith)
    t hpos hdiag horth).trans
    (mul_le_mul_of_nonneg_right hprofile (sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le)))

/-- Only the projected separation scale remains as an analytic hypothesis. -/
theorem dual_gaussian_le_106_automatic
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {L u : ℝ} (hL : 0 < L) (hu : 101/2000 ≤ u)
    (hsize : L^2 ≤ (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det)
    (hscale : 43 ≤ u*L^2) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤ 106 := by
  have hf := dual_gaussian_le_87_image_automatic p hp b hb hi F hF hu
  have hr := dualResidual_finite_image_bound p hp b hb hi F hF (u := u)
    hL (by linarith) hsize
  exact (hf.trans (mul_le_mul_of_nonneg_left hr (by norm_num))).trans
    (dual_combined_numeric hscale)

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_87_image_automatic

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_106_automatic
