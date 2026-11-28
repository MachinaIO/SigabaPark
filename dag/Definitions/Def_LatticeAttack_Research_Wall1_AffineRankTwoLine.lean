import Definitions.Def_LatticeAttack_Research_Wall1_AffineTripleLine

set_option autoImplicit true

/-! Every rank-two augmented input family lies on a single affine line. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Matrix
open scoped Classical
variable {q m n h : ℕ} [Fact q.Prime]

/-- Any three selected rows of a rank-two family containing distinct endpoints have rank two. -/
theorem inputRows_restrict_three_rank_two (z : Fin h → Point m n q)
    (hr : (inputRows z).rank = 2) (a b c : Fin h) (hne : (z a).2 ≠ (z b).2) :
    (inputRows ![z a, z b, z c]).rank = 2 := by
  let r : Fin 3 → Fin h := ![a, b, c]
  have he : inputRows ![z a, z b, z c] = (inputRows z).submatrix r id := by
    ext i j
    fin_cases i <;> rfl
  have hlo := inputRows_rank_ge_two ![z a, z b, z c] 0 1 hne
  have hhi := Matrix.rank_submatrix_le (inputRows z) r id
  rw [← he, hr] at hhi
  exact le_antisymm hhi hlo

/-- Every input lies on the affine line determined by any two distinct endpoints. -/
theorem rank_two_inputs_affine_line (z : Fin h → Point m n q)
    (hr : (inputRows z).rank = 2) (a b : Fin h) (hne : (z a).2 ≠ (z b).2)
    (c : Fin h) :
    ∃ t : ZMod q, (z c).2 = (1-t) • (z a).2 + t • (z b).2 := by
  have htr := inputRows_restrict_three_rank_two z hr a b c hne
  simpa using inputRows_rank_two_affine_line ![z a, z b, z c] hne htr

/-- Compatibility restricts to any three selected rows, including repeated rows. -/
theorem compatible_restrict_three (z : Fin h → Point m n q)
    (hc : ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin)
    (a b c : Fin h) :
    ∀ i, outputRows ![z a, z b, z c] i ∈
      LinearMap.range (inputRows ![z a, z b, z c]).mulVecLin := by
  intro i
  obtain ⟨v, hv⟩ := hc i
  refine ⟨v, ?_⟩
  ext j
  fin_cases j
  · exact congrFun hv a
  · exact congrFun hv b
  · exact congrFun hv c

/-- A compatible rank-two family has the same affine parameter in both input and output blocks. -/
theorem rank_two_compatible_affine_line (z : Fin h → Point m n q)
    (hr : (inputRows z).rank = 2) (a b : Fin h) (hne : (z a).2 ≠ (z b).2)
    (hc : ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin)
    (c : Fin h) :
    ∃ t : ZMod q,
      (z c).2 = (1-t) • (z a).2 + t • (z b).2 ∧
      (z c).1 = (1-t) • (z a).1 + t • (z b).1 := by
  obtain ⟨t, ht⟩ := rank_two_inputs_affine_line z hr a b hne c
  refine ⟨t, ht, ?_⟩
  exact compatible_outputs_affine_line ![z a, z b, z c] t ht
    (compatible_restrict_three z hc a b c)

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.AffineGraphMoments.rank_two_inputs_affine_line
#print axioms SigabaNeo.Wall1.AffineGraphMoments.rank_two_compatible_affine_line
