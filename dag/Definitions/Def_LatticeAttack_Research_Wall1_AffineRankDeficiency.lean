import Definitions.Def_LatticeAttack_Research_Wall1_AffineGraphMoments

set_option autoImplicit true

/-! Every deficient augmented row family has an explicit affine-dependence witness. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Finset Matrix
open scoped Classical
variable {q m n h : ℕ} [Fact q.Prime]

/-- A deficient augmented tuple contains a row in the span of all the other rows. -/
theorem inputRows_rank_deficient_augmented (z : Fin h → Point m n q)
    (hr : (inputRows z).rank < h) :
    ∃ j : Fin h, ∃ c : Fin h → ZMod q,
      augmented (z j).2 = ∑ i ∈ univ.erase j, c i • augmented (z i).2 := by
  have hdep : ¬ LinearIndependent (ZMod q) (inputRows z).row := by
    intro hi
    have he := hi.rank_matrix
    simp only [Fintype.card_fin] at he
    omega
  obtain ⟨g, hg, j, hgj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c : Fin h → ZMod q := fun i ↦ -(g j)⁻¹ * g i
  refine ⟨j, c, ?_⟩
  have hs : (∑ i ∈ univ.erase j, g i • (inputRows z).row i) +
      g j • (inputRows z).row j = 0 := by
    rw [sum_erase_add _ _ (mem_univ j)]
    exact hg
  have he : (∑ i ∈ univ.erase j, g i • (inputRows z).row i) =
      -(g j • (inputRows z).row j) := eq_neg_of_add_eq_zero_left hs
  have hc : (∑ i ∈ univ.erase j, c i • (inputRows z).row i) =
      (inputRows z).row j := by
    calc
      _ = (-(g j)⁻¹) • ∑ i ∈ univ.erase j, g i • (inputRows z).row i := by
        rw [smul_sum]
        apply sum_congr rfl
        intro i hi
        exact mul_smul _ _ _
      _ = (-(g j)⁻¹) • (-(g j • (inputRows z).row j)) := by rw [he]
      _ = _ := by simp [smul_smul, hgj]
  exact hc.symm

/-- The constant augmented coordinate forces affine coefficients to sum to one. -/
theorem inputRows_rank_deficient_affine (z : Fin h → Point m n q)
    (hr : (inputRows z).rank < h) :
    ∃ j : Fin h, ∃ c : Fin h → ZMod q,
      (∑ i ∈ univ.erase j, c i) = 1 ∧
      (z j).2 = ∑ i ∈ univ.erase j, c i • (z i).2 := by
  obtain ⟨j, c, hc⟩ := inputRows_rank_deficient_augmented z hr
  refine ⟨j, c, ?_, ?_⟩
  · have hh := congrFun hc 0
    simpa only [augmented, Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_one] using hh.symm
  · funext l
    have hh := congrFun hc l.succ
    simpa only [augmented, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply] using hh

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.AffineGraphMoments.inputRows_rank_deficient_augmented
#print axioms SigabaNeo.Wall1.AffineGraphMoments.inputRows_rank_deficient_affine
