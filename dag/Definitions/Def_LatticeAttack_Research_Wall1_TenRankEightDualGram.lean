import Definitions.Def_LatticeAttack_Research_Wall1_TenRankEightDualMinor
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

set_option autoImplicit true

/-! Gram determinant separation for the integer lift of the modular dual code. -/
noncomputable section
namespace SigabaNeo.Wall1.TenCoefficientDual.RankEight
open Matrix
open scoped RealInnerProductSpace

/-- A full-row-rank real matrix has an invertible coordinate minor. -/
theorem exists_nonzero_three_minor (M : Matrix (Fin 3) (Fin 10) ℝ)
    (hr : M.rank = 3) : ∃ a : Fin 3 ↪ Fin 10, (M.submatrix id a).det ≠ 0 := by
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype ι := Fintype.ofInjective b hb
  have hcard : Fintype.card ι = 3 := by
    rw [← hr, rank_eq_finrank_span_cols, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin 3 ↪ Fin 10 := ⟨fun i ↦ b (e i), hb.comp e.injective⟩
  have hl : LinearIndependent ℝ (M.submatrix id a).col := hli.comp e e.injective
  exact ⟨a, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero⟩

/-- Each squared coordinate minor is bounded by the full Gram determinant. -/
theorem minor_sq_le_gram_det (M : Matrix (Fin 3) (Fin 10) ℝ)
    (a : Fin 3 ↪ Fin 10) :
    (M.submatrix id a).det^2 ≤
      (Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (M i) : Fin 3 → EuclideanSpace ℝ (Fin 10))).det := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 10) := fun i ↦ WithLp.toLp 2 (M i)
  let y : Fin 3 → EuclideanSpace ℝ (Fin 10) := fun i ↦ EuclideanSpace.basisFun _ ℝ (a i)
  have hy : Orthonormal ℝ y := (EuclideanSpace.basisFun (Fin 10) ℝ).orthonormal.comp a a.injective
  have hg : Matrix.gram ℝ y = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr hy
  have hm : (Matrix.of fun i j ↦ ⟪x j, y i⟫) = (M.submatrix id a).transpose := by
    ext i j
    exact EuclideanSpace.inner_basisFun_real (Fin 10) (x j) (a i)
  have h := real_inner_mul_inner_self_le
    (exteriorPower.ιMulti ℝ 3 x) (exteriorPower.ιMulti ℝ 3 y)
  rw [exteriorPower.inner_ιMulti_ιMulti, hm, Matrix.det_transpose,
    exteriorPower.inner_ιMulti_self, exteriorPower.inner_ιMulti_self, hg,
    Matrix.det_one, mul_one] at h
  simpa only [pow_two] using h

/-- Three independent dual integer vectors have squared covolume at least q^2. -/
theorem dual_gram_det_lower
    (p : SlackMomentCertificate.CoefficientEncoding 10 8)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 10 8)
    (W : Matrix (Fin 3) (Fin 10) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hr : (W.map (fun x ↦ (x : ℝ))).rank = 3) :
    (3329 : ℝ)^2 ≤ (Matrix.gram ℝ
      (fun i ↦ WithLp.toLp 2 (fun j ↦ (W i j : ℝ)) :
        Fin 3 → EuclideanSpace ℝ (Fin 10))).det := by
  let M := W.map (fun x ↦ (x : ℝ))
  obtain ⟨a,ha⟩ := exists_nonzero_three_minor M hr
  have hd : (M.submatrix id a).det = ((W.submatrix id a).det : ℝ) :=
    (Int.cast_det _).symm
  have hn : (W.submatrix id a).det ≠ 0 := by
    intro hz
    apply ha
    rw [hd, hz, Int.cast_zero]
  have hlo : (3329 : ℝ)^2 ≤ (M.submatrix id a).det^2 := by
    rw [hd]
    exact_mod_cast nonzero_dual_minor_sq_lower p hp W hW a hn
  exact hlo.trans (minor_sq_le_gram_det M a)

/-- Adding arbitrary multiples of other rows preserves the Gram determinant. -/
theorem gram_det_row_elimination
    (x : Fin 3 → EuclideanSpace ℝ (Fin 10)) (i : Fin 3)
    (c : Fin 3 → ℝ) (hc : c i = 1) :
    (Matrix.gram ℝ (Function.update x i (∑ l, c l • x l))).det =
      (Matrix.gram ℝ x).det := by
  have hw : exteriorPower.ιMulti ℝ 3 (Function.update x i (∑ l, c l • x l)) =
      exteriorPower.ιMulti ℝ 3 x := by
    rw [(exteriorPower.ιMulti ℝ 3).map_update_sum]
    rw [Finset.sum_eq_single i]
    · simp [hc]
    · intro b _ hb
      rw [(exteriorPower.ιMulti ℝ 3).map_update_smul,
        (exteriorPower.ιMulti ℝ 3).map_update_self _ (Ne.symm hb), smul_zero]
    · simp
  rw [← exteriorPower.inner_ιMulti_self, hw, exteriorPower.inner_ιMulti_self]

/-- A vector orthogonal to the other two factors out of the Gram determinant. -/
theorem gram_det_orthogonal_first (x : Fin 3 → EuclideanSpace ℝ (Fin 10))
    (ho : ∀ j : Fin 2, ⟪x 0, x j.succ⟫ = 0) :
    (Matrix.gram ℝ x).det = ‖x 0‖^2 *
      (Matrix.gram ℝ (fun j : Fin 2 ↦ x j.succ)).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · simp [Matrix.gram, Matrix.submatrix]
  · intro b _ hb
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hb
    simp [Matrix.gram, ho j]
  · simp

/-- Orthogonal row elimination yields the sharper residual bound with the actual
two-vector Gram determinant, rather than the product of three energies. -/
theorem dual_orthogonal_residual_gram_lower
    (p : SlackMomentCertificate.CoefficientEncoding 10 8)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 10 8)
    (W : Matrix (Fin 3) (Fin 10) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hr : (W.map (fun x ↦ (x : ℝ))).rank = 3)
    (c : Fin 3 → ℝ) (hc : c 0 = 1)
    (ho : ∀ j : Fin 2, inner ℝ
      (∑ l, c l • (WithLp.toLp 2 (fun k ↦ (W l k : ℝ)) : EuclideanSpace ℝ (Fin 10)))
      (WithLp.toLp 2 (fun k ↦ (W j.succ k : ℝ))) = 0) :
    (3329 : ℝ)^2 ≤
      ‖∑ l, c l • (WithLp.toLp 2 (fun k ↦ (W l k : ℝ)) : EuclideanSpace ℝ (Fin 10))‖^2 *
      (Matrix.gram ℝ (fun j : Fin 2 ↦
        (WithLp.toLp 2 (fun k ↦ (W j.succ k : ℝ)) : EuclideanSpace ℝ (Fin 10)))).det := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 10) := fun l ↦ WithLp.toLp 2 (fun k ↦ (W l k : ℝ))
  let y := Function.update x 0 (∑ l, c l • x l)
  have hy : ∀ j : Fin 2, ⟪y 0, y j.succ⟫ = 0 := by
    intro j
    simpa [y, Function.update] using ho j
  have heq := gram_det_row_elimination x 0 c hc
  have hf := gram_det_orthogonal_first y hy
  have hlo := dual_gram_det_lower p hp W hW hr
  change (3329 : ℝ)^2 ≤ (Matrix.gram ℝ x).det at hlo
  rw [← heq] at hlo
  change (3329 : ℝ)^2 ≤ (Matrix.gram ℝ y).det at hlo
  rw [hf] at hlo
  simpa [y, Function.update, x] using hlo

end SigabaNeo.Wall1.TenCoefficientDual.RankEight
#print axioms SigabaNeo.Wall1.TenCoefficientDual.RankEight.dual_gram_det_lower

#print axioms SigabaNeo.Wall1.TenCoefficientDual.RankEight.dual_orthogonal_residual_gram_lower
