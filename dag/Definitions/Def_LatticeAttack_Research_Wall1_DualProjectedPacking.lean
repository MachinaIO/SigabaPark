import Definitions.Def_LatticeAttack_Research_Wall1_DualProjectionSeparation
import Definitions.Def_LatticeAttack_Research_Wall1_SphericalPacking

set_option autoImplicit true

/-! Pairwise separation of the projected integer dual image. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Matrix Submodule

/-- Real Euclidean realization of an integer vector. -/
def dualLift (w : Fin 7 → ℤ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun k ↦ (w k : ℝ))

/-- Remove the component in the real span of a fixed three-vector family. -/
def dualResidual (b : Fin 3 → Fin 7 → ℤ) (w : Fin 7 → ℤ) :
    EuclideanSpace ℝ (Fin 7) :=
  dualLift w - (span ℝ (Set.range (fun j ↦ dualLift (b j)))).starProjection (dualLift w)

/-- The residual map respects subtraction. -/
theorem dualResidual_sub (b : Fin 3 → Fin 7 → ℤ) (u v : Fin 7 → ℤ) :
    dualResidual b (u - v) = dualResidual b u - dualResidual b v := by
  have heq : dualLift (u - v) = dualLift u - dualLift v := by
    ext k
    simp [dualLift]
  simp only [dualResidual, heq, map_sub]
  abel

/-- Distinct projected dual vectors are uniformly separated; this concerns image
points, not multiplicities of the original integer vectors in a fiber. -/
theorem dualResidual_pairwise_separation
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ) (u v : Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hu : ∀ j, ∑ k, (u k : ZMod 3329) * p.2 k j = 0)
    (hv : ∀ j, ∑ k, (v k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (hne : dualResidual b u ≠ dualResidual b v) :
    (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det ≤
      dist (dualResidual b u) (dualResidual b v)^2 := by
  have hw : ∀ j, ∑ k, ((u - v) k : ZMod 3329) * p.2 k j = 0 := by
    intro j
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, hu j, hv j, sub_self]
  have hn : dualLift (u - v) ∉ span ℝ (Set.range (fun j ↦ dualLift (b j))) := by
    intro hm
    have hz : dualResidual b (u - v) = 0 := by
      rw [dualResidual, Submodule.starProjection_eq_self_iff.mpr hm, sub_self]
    rw [dualResidual_sub, sub_eq_zero] at hz
    exact hne hz
  have h := (dual_projection_separation_of_outside p hp b (u - v) hb hw hi hn).2
  change (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det ≤
    ‖dualResidual b (u - v)‖^2 at h
  simpa only [dualResidual_sub, dist_eq_norm] using h

/-- A Gaussian bound for any injectively indexed nonzero projected dual image.
The ambient dimension seven is used here; this does not include fiber weights. -/
theorem dualResidual_gaussian_packing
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
      128 * Real.Gamma (1 + (7 : ℝ)/2) * (2/(u*L^2))^((7 : ℝ)/2) := by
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
  convert gaussianPacking_of_separation
    (E := EuclideanSpace ℝ (Fin 7)) (d := 7) (by simp) (by norm_num)
    (fun i ↦ dualResidual b (w i)) hL hu hf hs using 1 <;> norm_num

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualResidual_pairwise_separation

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualResidual_gaussian_packing
