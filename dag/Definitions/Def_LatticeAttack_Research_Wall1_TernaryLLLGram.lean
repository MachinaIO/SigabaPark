import Definitions.Def_LatticeAttack_Research_Wall1_RectangularLLLProfile

set_option autoImplicit true

/-! The ternary Gram determinant equals the product of orthogonal squared lengths. -/
noncomputable section
namespace SigabaNeo.LLL.Algorithm
open Matrix InnerProductSpace

/-- Integer Gram determinants cast to the Euclidean Gram determinant. -/
theorem gramDet_real {n d : ℕ} (B : Rows n d) :
    (gramDet B : ℝ) = (Matrix.gram ℝ (realRows B)).det := by
  unfold gramDet
  rw [Int.cast_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.gram, realRows, realVec, rationalRow,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change ((∑ k, B i k * B j k : ℤ) : ℝ) = _
  simp [Int.cast_sum, Int.cast_mul, mul_comm]

/-- Exact three-vector product identity, including nonsquare ambient matrices. -/
theorem ternary_gram_eq_orthogonal_product {d : ℕ} (B : Rows 3 d) :
    (Matrix.gram ℝ (realRows B)).det =
      ‖gramSchmidt ℝ (realRows B) 0‖^2 *
      ‖gramSchmidt ℝ (realRows B) 1‖^2 *
      ‖gramSchmidt ℝ (realRows B) 2‖^2 := by
  have h := gramDet_prefix B (2 : Fin 3)
  have hp : prefixRows B (2 : Fin 3) = B := by ext i j; rfl
  rw [hp] at h
  have hh := congrArg (fun q : ℚ ↦ (q : ℝ)) h
  push_cast at hh
  rw [gramDet_real] at hh
  simpa [Fin.prod_univ_succ, normSq_real, mul_assoc] using hh

end SigabaNeo.LLL.Algorithm
#print axioms SigabaNeo.LLL.Algorithm.ternary_gram_eq_orthogonal_product
