import Definitions.Def_LatticeAttack_Research_Wall1_TernaryLLLGram

/-! Real Gram determinant identity for every prefix of a rectangular integer basis. -/
noncomputable section
set_option autoImplicit false
namespace SigabaNeo.LLL.Algorithm
open InnerProductSpace

/-- Prefix determinants equal products of the original family's orthogonal energies. -/
theorem prefix_gram_eq_orthogonal_product {n d : ℕ} (B : Rows n d) (j : Fin n) :
    (Matrix.gram ℝ (realRows (prefixRows B j))).det =
      ∏ a : Fin (j.val + 1), ‖gramSchmidt ℝ (realRows B) (a.castLE j.isLt)‖^2 := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (gramDet_prefix B j)
  push_cast at h
  rw [← gramDet_real (prefixRows B j)]
  simpa only [normSq_real] using h

end SigabaNeo.LLL.Algorithm
#print axioms SigabaNeo.LLL.Algorithm.prefix_gram_eq_orthogonal_product
