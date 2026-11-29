import Definitions.Def_LatticeAttack_Research_Wall1_AffineTripleRank

set_option autoImplicit true

/-! All-order absolute rank error, retaining the compatible deficient mass explicitly. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Finset
open scoped Classical
variable {q m n h : ℕ} [Fact q.Prime]

lemma rankWeight_nonneg (z : Fin h → Point m n q) : 0 ≤ rankWeight z := by
  unfold rankWeight
  split_ifs <;> positivity

theorem rankWeight_abs_error (z : Fin h → Point m n q) :
    |rankWeight z - 1/(q : ℝ)^(h*m)| ≤
      (if (inputRows z).rank < h then 1/(q : ℝ)^(h*m) else 0) +
      (if (inputRows z).rank < h then rankWeight z else 0) := by
  by_cases hr : (inputRows z).rank < h
  · simp only [ite_eq_left hr]
    have he := abs_sub (rankWeight z) (1/(q : ℝ)^(h*m))
    rw [abs_of_nonneg (rankWeight_nonneg z), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(q : ℝ)^(h*m))] at he
    linarith
  · have hle : (inputRows z).rank ≤ h := by
      simpa using Matrix.rank_le_card_height (inputRows z)
    have he : (inputRows z).rank = h := by omega
    simp only [rankWeight_of_full_row_rank z he, sub_self, abs_zero, ite_eq_right hr,
      zero_add, le_refl]

theorem sum_rankWeight_abs_error {α : Type*} (S : Finset α)
    (z : α → Fin h → Point m n q) :
    ∑ e ∈ S, |rankWeight (z e) - 1/(q : ℝ)^(h*m)| ≤
      ((S.filter fun e ↦ (inputRows (z e)).rank < h).card : ℝ)/(q : ℝ)^(h*m) +
        ∑ e ∈ S.filter (fun e ↦ (inputRows (z e)).rank < h), rankWeight (z e) := by
  apply (sum_le_sum (fun e _ ↦ rankWeight_abs_error (z e))).trans_eq
  rw [sum_add_distrib]
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  ring

end SigabaNeo.Wall1.AffineGraphMoments
#print axioms SigabaNeo.Wall1.AffineGraphMoments.sum_rankWeight_abs_error
