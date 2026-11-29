import Definitions.Def_LatticeAttack_Research_Wall1_DualMinorDivisibility
import Mathlib.Analysis.InnerProductSpace.Orientation

set_option autoImplicit true

/-! Energy bounds discharge the determinant cutoff for short dual vectors. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Matrix Module

/-- Hadamard's squared bound in the four-coordinate real space. -/
theorem det_sq_le_row_energy (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det^2 ≤ ∏ i, ∑ j, (M i j)^2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let b (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun j ↦ M i j)
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨by simp⟩
  have hh := e.toBasis.orientation.abs_volumeForm_apply_le b
  rw [e.toBasis.orientation.volumeForm_robust e rfl] at hh
  have hm : e.toBasis.toMatrix b = M.transpose := by ext i j; rfl
  have hd : e.toBasis.det b = M.det := by rw [Basis.det_apply, hm, det_transpose]
  rw [hd] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg M.det) hh 2
  rw [sq_abs, ← prod_pow] at hs
  simpa only [EuclideanSpace.real_norm_sq_eq, b] using hs

/-- Every coordinate minor of four dual vectors of squared lengths at most 57 vanishes. -/
theorem short_dual_minor_zero (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hE : ∀ i, ∑ j, (W i j)^2 ≤ 57) (columns : Fin 4 ↪ Fin 7) :
    (W.submatrix id columns).det = 0 := by
  apply dual_minor_eq_zero_of_budget p hp W hW columns
  let M : Matrix (Fin 4) (Fin 4) ℝ := (W.submatrix id columns).map (fun x ↦ (x : ℝ))
  have he (i : Fin 4) : (∑ j, (M i j)^2) ≤ (57 : ℝ) := by
    have hsub : (∑ j, (W i (columns j))^2) ≤ ∑ j, (W i j)^2 := by
      calc
        _ = ∑ j ∈ univ.image columns, (W i j)^2 :=
          (sum_image (fun _ _ _ _ h ↦ columns.injective h)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ ↦ sq_nonneg (W i j))
    have hi := hsub.trans (hE i)
    change (∑ j, (W i (columns j) : ℝ)^2) ≤ 57
    exact_mod_cast hi
  have hh := det_sq_le_row_energy M
  have hu : (∏ i, ∑ j, (M i j)^2) ≤ (57 : ℝ)^4 := by
    calc
      _ ≤ ∏ _i : Fin 4, (57 : ℝ) :=
        prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun j _ ↦ sq_nonneg _)) (fun i _ ↦ he i)
      _ = _ := by simp
  have hbound := hh.trans hu
  have hd : M.det = ((W.submatrix id columns).det : ℝ) := (Int.cast_det _).symm
  rw [hd] at hbound
  exact_mod_cast hbound

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.short_dual_minor_zero
