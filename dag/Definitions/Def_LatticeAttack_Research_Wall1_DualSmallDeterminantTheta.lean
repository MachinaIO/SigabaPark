import Definitions.Def_LatticeAttack_Research_Wall1_DualSmallDeterminant

set_option autoImplicit true

/-! Summability and a full theta bound in the small-determinant case. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset
open scoped Classical

/-- The finite bounds control the convergent full dual theta series as well. -/
theorem dual_theta_le_106_of_small_det
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (hdet : (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det ≤ 13000)
    {u : ℝ} (hu : 101/2000 ≤ u) :
    Summable (fun w : integerDual p ↦ Real.exp (-u * ‖dualLift w.val‖^2)) ∧
      (∑' w : integerDual p, Real.exp (-u * ‖dualLift w.val‖^2)) ≤ 106 := by
  have hfinite (T : Finset (integerDual p)) :
      (∑ w ∈ T, Real.exp (-u * ‖dualLift w.val‖^2)) ≤ 106 := by
    have hF (w : Fin 7 → ℤ) (hw : w ∈ T.image Subtype.val) : w ∈ integerDual p := by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact v.property
    have h := dual_gaussian_le_106_of_small_det p hp b hb hi hdet
      (T.image Subtype.val) hF hu
    rw [sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h)] at h
    exact h
  have hn : 0 ≤ (fun w : integerDual p ↦ Real.exp (-u * ‖dualLift w.val‖^2)) :=
    fun _ ↦ (Real.exp_pos _).le
  exact ⟨summable_of_sum_le hn hfinite, Real.tsum_le_of_sum_le hn hfinite⟩

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_theta_le_106_of_small_det
