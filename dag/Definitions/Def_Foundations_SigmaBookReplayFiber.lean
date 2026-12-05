import Definitions.Def_Foundations_SigmaSessionFiber

/-! Book replay conditioned on reaching a marked query. The new challenge
and all later randomness are independent. Selection may inspect that entire
continuation, and may correlate different sessions. -/
namespace Foundations.SigmaBookReplayFiber
open SigmaSchedule SigmaSessionCoupling
variable {C S : Type} [Fintype C] [Nonempty C] [DecidableEq C] [Fintype S] [Nonempty S]
noncomputable def density (ok : C → S → Bool) := avg (fun c => avg (fun s => if ok c s then (1:ℝ) else 0))
noncomputable def retry (ok : C → S → Bool) (old : C) :=
  avg (fun c => avg (fun s => if c≠old ∧ ok c s then (1:ℝ) else 0))
theorem hit (ok : C → S → Bool) (old : C) : density ok - 1/(Fintype.card C:ℝ) ≤ retry ok old := by
  have point (c : C) : avg (fun s => if ok c s then (1:ℝ) else 0) ≤
      avg (fun s => if c≠old ∧ ok c s then (1:ℝ) else 0) + (if c=old then 1 else 0) := by
    by_cases h : c=old
    · subst c
      simp only [ne_eq,not_true_eq_false,false_and,ite_false,avg_const,ite_true,zero_add]
      apply Finset.expect_le Finset.univ_nonempty
      intro s _;split <;> norm_num
    · simp [h]
  have H := Finset.expect_le_expect (s:=Finset.univ) (fun c _ => point c)
  have mass : avg (fun c => if c=old then (1:ℝ) else 0)=1/(Fintype.card C:ℝ) := by
    simpa using avg_mem ({old}:Finset C) 1
  change density ok ≤ _ at H
  rw [Finset.expect_add_distrib] at H
  change density ok ≤ retry ok old + avg _ at H
  linarith
theorem charge (ok : C → S → Bool) (old : C) (K : ℕ) (bound : K≤Fintype.card C) :
    density ok * price K (Fintype.card C) (density ok) ≤ 2 ∧
    ((K:ℝ)≤price K (Fintype.card C) (density ok) ∨
       1≤retry ok old*price K (Fintype.card C) (density ok)) := by
  apply (prices K _ bound Fintype.card_pos _ _ ?_ (hit ok old)).2
  apply Finset.expect_nonneg
  intro c _;apply Finset.expect_nonneg
  intro s _;split <;> norm_num
end Foundations.SigmaBookReplayFiber
