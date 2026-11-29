import Definitions.Def_LatticeAttack_Research_Wall1_DualProjectedPacking
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit true

/-! Packing in the actual four-dimensional projected space. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule

/-- The nonzero residual Gaussian sum admits a four-dimensional packing bound.
As before, indexing must be injective on the residual image. -/
theorem dualResidual_gaussian_packing_four
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    {ι : Type*} (w : ι → Fin 7 → ℤ)
    (hw : ∀ i j, ∑ k, (w i k : ZMod 3329) * p.2 k j = 0)
    (hinj : Function.Injective (fun i ↦ dualResidual b (w i)))
    (hn : ∀ i, dualResidual b (w i) ≠ 0)
    {L u : ℝ} (hL : 0 < L) (hu : 0 < u)
    (hsize : L^2 ≤ (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det) :
    (∑' i, Real.exp (-(u * ‖dualResidual b (w i)‖^2))) ≤
      100 * (2/(u*L^2))^2 := by
  have hzero : dualLift 0 = 0 := by ext k; simp [dualLift]
  have hz : dualResidual b 0 = 0 := by simp [dualResidual, hzero]
  have hf (i : ι) : L ≤ ‖dualResidual b (w i)‖ := by
    have h := dualResidual_pairwise_separation p hp b (w i) 0 hb (hw i)
      (by intro j; simp) hi (by simpa [hz] using hn i)
    rw [hz, dist_zero_right] at h
    have hh := hsize.trans h
    nlinarith [norm_nonneg (dualResidual b (w i))]
  have hs : Pairwise (fun i j : ι ↦ L ≤ ‖dualResidual b (w i) - dualResidual b (w j)‖) := by
    intro i j hij
    have h := dualResidual_pairwise_separation p hp b (w i) (w j) hb (hw i) (hw j)
      hi (hinj.ne hij)
    rw [dist_eq_norm] at h
    have hh := hsize.trans h
    nlinarith [norm_nonneg (dualResidual b (w i) - dualResidual b (w j))]
  let S := span ℝ (Set.range (fun j ↦ dualLift (b j)))
  have hS : Module.finrank ℝ S = 3 := by
    simpa [S] using finrank_span_eq_card hi
  have hdim : Module.finrank ℝ Sᗮ = 4 := by
    have h := S.finrank_add_finrank_orthogonal
    rw [hS] at h
    norm_num at h
    omega
  let r (i : ι) : Sᗮ :=
    ⟨dualResidual b (w i), S.sub_starProjection_mem_orthogonal (dualLift (w i))⟩
  have h := gaussianPacking_of_separation (E := Sᗮ) (d := 4) hdim (by norm_num)
    r hL hu hf hs
  have hg : Real.Gamma (3 : ℝ) = 2 := by
    simpa using Real.Gamma_nat_eq_factorial 2
  norm_num [hg, Real.rpow_two] at h
  exact h

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualResidual_gaussian_packing_four
