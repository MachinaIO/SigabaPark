import Definitions.Def_LatticeAttack_Research_Wall1_TenRankEightDualGram

/-! Integer span containment controls binary Gram determinants. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1
open Matrix Submodule Finset
open scoped RealInnerProductSpace

/-- Binary Gram determinants transform by the square of the coefficient determinant. -/
theorem binary_gram_combination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 2 → E) (c : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.gram ℝ (fun i ↦ ∑ j, c i j • v j)).det =
      c.det^2 * (Matrix.gram ℝ v).det := by
  simp only [Matrix.det_fin_two, Matrix.gram_apply, Fin.sum_univ_two,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (v 1) (v 0)]
  ring

/-- An independent integer pair in the integer span of another pair has at least
that pair's Gram determinant. This applies even to a nonsaturated sublattice. -/
theorem binary_gram_le_of_span_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : Fin 2 → E)
    (hw : LinearIndependent ℝ w)
    (hspan : span ℤ (Set.range w) ≤ span ℤ (Set.range v)) :
    (Matrix.gram ℝ v).det ≤ (Matrix.gram ℝ w).det := by
  have hex (i : Fin 2) : ∃ c : Fin 2 → ℤ, ∑ j, c j • v j = w i := by
    apply (mem_span_range_iff_exists_fun ℤ).mp
    exact hspan (subset_span ⟨i, rfl⟩)
  choose c hc using hex
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ (c i j : ℝ)
  have he : (fun i ↦ ∑ j, A i j • v j) = w := by
    funext i
    simpa only [A, Int.cast_smul_eq_zsmul] using hc i
  have hg := binary_gram_combination v A
  rw [he] at hg
  have hdw := (Matrix.posDef_gram_of_linearIndependent hw).det_pos
  have hdv : 0 ≤ (Matrix.gram ℝ v).det := (Matrix.posSemidef_gram ℝ v).det_nonneg
  have had : A.det ≠ 0 := by intro h; rw [h] at hg; norm_num at hg; linarith
  let z : ℤ := (Matrix.of c).det
  have haz : A.det = (z : ℝ) := (Int.cast_det _).symm
  have hz : z ≠ 0 := by intro h; apply had; rw [haz,h,Int.cast_zero]
  have hzsq : (1 : ℤ) ≤ z^2 := by
    rcases (show z ≤ -1 ∨ 1 ≤ z by omega) with h | h <;> nlinarith
  have hsq : (1 : ℝ) ≤ A.det^2 := by rw [haz]; exact_mod_cast hzsq
  nlinarith

end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.binary_gram_le_of_span_le
