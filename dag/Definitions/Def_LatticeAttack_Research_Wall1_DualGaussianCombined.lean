import Definitions.Def_LatticeAttack_Research_Wall1_DualProjectedPackingFour
import Definitions.Def_LatticeAttack_Research_Wall1_DualFiber87

set_option autoImplicit true

/-! Finite projected-image mass and the resulting conditional full dual bound. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule Module
open scoped Classical

/-- The finite distinct residual image includes at most one origin contribution. -/
theorem dualResidual_finite_image_bound
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {L u : ℝ} (hL : 0 < L) (hu : 0 < u)
    (hsize : L^2 ≤ (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det) :
    (∑ z ∈ F.image (dualResidual b), Real.exp (-u * ‖z‖^2)) ≤
      1 + 100 * (2/(u*L^2))^2 := by
  let I := F.image (dualResidual b)
  let T := I.erase 0
  have hx (z : T) : ∃ w ∈ F, dualResidual b w = z.val :=
    mem_image.mp (mem_of_mem_erase z.property)
  choose w hw he using hx
  have hinj : Function.Injective (fun z : T ↦ dualResidual b (w z)) := by
    intro z z' h
    exact Subtype.ext (by simpa only [he] using h)
  have hn (z : T) : dualResidual b (w z) ≠ 0 := by
    rw [he]
    exact (mem_erase.mp z.property).1
  have h := dualResidual_gaussian_packing_four p hp b hb hi w
    (fun z ↦ hF (w z) (hw z)) hinj hn hL hu hsize
  simp_rw [he] at h
  rw [tsum_fintype] at h
  have hT : (∑ z ∈ T, Real.exp (-u * ‖z‖^2)) ≤ 100 * (2/(u*L^2))^2 := by
    rw [← Finset.sum_coe_sort T]
    simpa only [neg_mul] using h
  have hsum : (∑ z ∈ I, Real.exp (-u * ‖z‖^2)) ≤
      1 + ∑ z ∈ T, Real.exp (-u * ‖z‖^2) := by
    by_cases hz : (0 : EuclideanSpace ℝ (Fin 7)) ∈ I
    · have hh := sum_erase_add I (fun z ↦ Real.exp (-u * ‖z‖^2)) hz
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero] at hh
      dsimp [T]
      linarith
    · simp only [T, erase_eq_of_notMem hz]
      linarith
  exact hsum.trans (by linarith)

/-- A numeric scale at least 43 is enough to leave room below the dual target. -/
theorem dual_combined_numeric {s : ℝ} (hs : 43 ≤ s) :
    87 * (1 + 100 * (2/s)^2) ≤ 106 := by
  have hpos : 0 < s := by linarith
  have hdiv : (2 : ℝ)/s ≤ 2/43 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2/s) hdiv 2
  nlinarith

/-- A verified full-fiber profile and projected scale give an actual finite dual
Gaussian bound of 106; no fiber or image representation premise is needed. -/
theorem dual_gaussian_le_106
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j)))
    (a : Basis (Fin 3) ℤ (dualFiberLattice p b))
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ w ∈ F, w ∈ integerDual p)
    {L u : ℝ} (hL : 0 < L) (hu : 101/2000 ≤ u)
    (hsize : L^2 ≤ (3329 : ℝ)^2 / (Matrix.gram ℝ (fun j ↦ dualLift (b j))).det)
    (hscale : 43 ≤ u*L^2)
    (t : Fin 3 → EuclideanSpace ℝ (Fin 7))
    (pos : ∀ i, 0 < ‖t i‖)
    (diag : ∀ i, inner ℝ (t i) (a i).val = ‖t i‖^2)
    (orth : ∀ i j, i < j → inner ℝ (t j) (a i).val = 0)
    (h0 : 4 ≤ ‖t 0‖^2) (h1 : 2 ≤ ‖t 1‖^2) (h2 : 1 ≤ ‖t 2‖^2)
    (hdet : 32 ≤ ‖t 0‖^2 * ‖t 1‖^2 * ‖t 2‖^2) :
    (∑ w ∈ F, Real.exp (-u * ‖dualLift w‖^2)) ≤ 106 := by
  have hf := dual_gaussian_le_87_image p b a F hF hu t pos diag orth h0 h1 h2 hdet
  have hr := dualResidual_finite_image_bound p hp b hb hi F hF (u := u) hL (by linarith) hsize
  exact (hf.trans (mul_le_mul_of_nonneg_left hr (by norm_num))).trans
    (dual_combined_numeric hscale)

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualResidual_finite_image_bound
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_gaussian_le_106
