import Definitions.Def_LatticeAttack_Research_Wall1_ShortDualRankBound
import Mathlib.Logic.Function.Basic

set_option autoImplicit true

/-! Congruence-preserving energy bounds after real row elimination. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Matrix Submodule
open scoped Classical

/-- A full-row-rank real matrix has an invertible coordinate minor. -/
theorem exists_nonzero_four_minor (M : Matrix (Fin 4) (Fin 7) ℝ)
    (hr : M.rank = 4) : ∃ a : Fin 4 ↪ Fin 7, (M.submatrix id a).det ≠ 0 := by
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype ι := Fintype.ofInjective b hb
  have hcard : Fintype.card ι = 4 := by
    rw [← hr, rank_eq_finrank_span_cols, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin 4 ↪ Fin 7 := ⟨fun i ↦ b (e i), hb.comp e.injective⟩
  have hl : LinearIndependent ℝ (M.submatrix id a).col := hli.comp e e.injective
  exact ⟨a, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero⟩

/-- Hadamard bounds a coordinate minor by the full row energies. -/
theorem minor_sq_le_full_energy (M : Matrix (Fin 4) (Fin 7) ℝ)
    (a : Fin 4 ↪ Fin 7) :
    (M.submatrix id a).det^2 ≤ ∏ i, ∑ j, (M i j)^2 := by
  refine (det_sq_le_row_energy (M.submatrix id a)).trans ?_
  apply prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun j _ ↦ sq_nonneg _))
  intro i _
  change (∑ j, (M i (a j))^2) ≤ _
  calc
    _ = ∑ j ∈ univ.image a, (M i j)^2 :=
      (sum_image (fun _ _ _ _ h ↦ a.injective h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ ↦ sq_nonneg (M i j))

/-- Eliminate arbitrary real multiples of the other rows without losing the modular
minor lower bound. No modular constraint is imposed on the resulting residual. -/
theorem dual_residual_energy_product_lower
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hr : (W.map (fun x ↦ (x : ℝ))).rank = 4)
    (i : Fin 4) (c : Fin 4 → ℝ) (hc : c i = 1) :
    (3329 : ℝ)^2 ≤ ∏ k, ∑ j,
      ((W.map (fun x ↦ (x : ℝ))).updateRow i
        (∑ l, c l • (W.map (fun x ↦ (x : ℝ))) l) k j)^2 := by
  let M := W.map (fun x ↦ (x : ℝ))
  obtain ⟨a,ha⟩ := exists_nonzero_four_minor M hr
  have hd : (M.submatrix id a).det = ((W.submatrix id a).det : ℝ) :=
    (Int.cast_det _).symm
  have hn : (W.submatrix id a).det ≠ 0 := by
    intro hz
    apply ha
    rw [hd, hz, Int.cast_zero]
  have hlo : (3329 : ℝ)^2 ≤ (M.submatrix id a).det^2 := by
    rw [hd]
    exact_mod_cast nonzero_dual_minor_sq_lower p hp W hW a hn
  let N := M.updateRow i (∑ l, c l • M l)
  have heq : N.submatrix id a =
      (M.submatrix id a).updateRow i (∑ l, c l • (M.submatrix id a) l) := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp [N, Matrix.updateRow, Function.update, Matrix.submatrix, sum_apply]
    · simp [N, Matrix.updateRow, Function.update, Matrix.submatrix, hk]
  have hdet : (N.submatrix id a).det = (M.submatrix id a).det := by
    rw [heq, det_updateRow_sum, hc, one_smul]
  have hu := minor_sq_le_full_energy N a
  rw [hdet] at hu
  exact hlo.trans hu

/-- If the other three row energies are at most E, every residual with coefficient
one on the eliminated row has squared length at least q^2 / E^3. -/
theorem dual_residual_energy_lower
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hr : (W.map (fun x ↦ (x : ℝ))).rank = 4)
    (i : Fin 4) (c : Fin 4 → ℝ) (hc : c i = 1)
    (E : ℝ) (hE : 0 < E)
    (hrows : ∀ k, k ≠ i → (∑ j, (W k j : ℝ)^2) ≤ E) :
    (3329 : ℝ)^2 / E^3 ≤ ∑ j, (∑ l, c l * (W l j : ℝ))^2 := by
  let M := W.map (fun x ↦ (x : ℝ))
  let N := M.updateRow i (∑ l, c l • M l)
  let R : ℝ := ∑ j, (∑ l, c l * (W l j : ℝ))^2
  have hlo := dual_residual_energy_product_lower p hp W hW hr i c hc
  change (3329 : ℝ)^2 ≤ ∏ k, ∑ j, (N k j)^2 at hlo
  have hi : (∑ j, (N i j)^2) = R := by
    simp [N, Matrix.updateRow, Function.update, M, R, sum_apply]
  have ho (k : Fin 4) (hk : k ∈ univ.erase i) :
      (∑ j, (N k j)^2) ≤ E := by
    have hki := (mem_erase.mp hk).1
    simpa [N, Matrix.updateRow, Function.update, hki, M] using hrows k hki
  have hpE : (∏ k ∈ univ.erase i, ∑ j, (N k j)^2) ≤ E^3 := by
    calc
      _ ≤ ∏ _k ∈ univ.erase i, E :=
        prod_le_prod₀ (fun k _ ↦ sum_nonneg (fun j _ ↦ sq_nonneg _)) ho
      _ = _ := by simp
  have hR : 0 ≤ R := sum_nonneg (fun j _ ↦ sq_nonneg _)
  rw [← prod_erase_mul univ (fun k ↦ ∑ j, (N k j)^2) (mem_univ i), hi] at hlo
  apply (div_le_iff₀ (pow_pos hE 3)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hpE hR]

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_residual_energy_product_lower

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_residual_energy_lower
