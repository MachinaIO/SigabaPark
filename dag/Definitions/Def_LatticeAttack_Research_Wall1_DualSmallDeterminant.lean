import Definitions.Def_LatticeAttack_Research_Wall1_DualFiber87Automatic

set_option autoImplicit true

/-! A concrete determinant range in which projected separation is sufficient. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset

/-- An independent dual triple of Gram determinant at most 13000 suffices for
uniform control of every finite dual Gaussian sum. -/
theorem dual_gaussian_le_106_of_small_det
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (hdet : (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det ≤ 13000)
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {u : ℝ} (hu : 101/2000 ≤ u) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤ 106 := by
  let L : ℝ := Real.sqrt ((3329 : ℝ)^2 / 13000)
  have hL : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hsq : L^2 = (3329 : ℝ)^2 / 13000 := Real.sq_sqrt (by norm_num)
  have hd := dual_ternary_gram_lower p hp b hb hi
  have hsize : L^2 ≤ (3329 : ℝ)^2 /
      (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det := by
    rw [hsq]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hdet
  have hscale : 43 ≤ u*L^2 := by
    rw [hsq]
    have hh := mul_le_mul_of_nonneg_right hu
      (by norm_num : (0 : ℝ) ≤ (3329 : ℝ)^2 / 13000)
    linarith
  exact dual_gaussian_le_106_automatic p hp b hb hi F hF hL hu hsize hscale

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_106_of_small_det
