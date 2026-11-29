import Definitions.Def_LatticeAttack_Research_Wall1_ShortDualMinorBound
import Definitions.Def_LatticeAttack_Research_Wall1_RankPreservingDeletionMultiplicity

set_option autoImplicit true

/-! Short dual vectors have real rank at most three, not merely modular rank. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Matrix Submodule
open scoped Classical

private theorem rank_le_three_of_minors_zero (M : Matrix (Fin 4) (Fin 7) ℝ)
    (hz : ∀ a : Fin 4 ↪ Fin 7, (M.submatrix id a).det = 0) : M.rank ≤ 3 := by
  by_contra hn
  have hu := rank_le_card_height M
  have hr : M.rank = 4 := by simp only [Fintype.card_fin] at hu; omega
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype ι := Fintype.ofInjective b hb
  have hcard : Fintype.card ι = 4 := by
    rw [← hr, rank_eq_finrank_span_cols, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin 4 ↪ Fin 7 := ⟨fun i ↦ b (e i), hb.comp e.injective⟩
  have hl : LinearIndependent ℝ (M.submatrix id a).col := hli.comp e e.injective
  have hi := Matrix.linearIndependent_col_iff_isUnit.mp hl
  have hd : (M.submatrix id a).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hi).ne_zero
  exact hd (hz a)

/-- Any four integer dual vectors with squared lengths at most 57 are real-linearly dependent. -/
theorem short_dual_real_rank_le_three (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hE : ∀ i, ∑ j, (W i j)^2 ≤ 57) :
    (W.map (fun x ↦ (x : ℝ))).rank ≤ 3 := by
  apply rank_le_three_of_minors_zero
  intro a
  have hz := short_dual_minor_zero p hp W hW hE a
  have hc := congrArg (fun x : ℤ ↦ (x : ℝ)) hz
  rw [Int.cast_det, Int.cast_zero] at hc
  exact hc

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.short_dual_real_rank_le_three
