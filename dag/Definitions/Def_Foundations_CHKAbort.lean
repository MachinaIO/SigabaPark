import Definitions.Def_Foundations_CHKMany

/-! # Exact full distinguishing-advantage bound
The selective IBE distinguisher returns an independent fair bit upon seeing
a valid fresh target-key signature. This gives the coefficient one on the
strong-signature term in the book's difference-of-probabilities convention. -/
namespace Foundations.CHKTranscript
variable {I C S M K R : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]
noncomputable def abortWin (t : Tape I C S M K) (b : Bool) : ℝ :=
  if forged t b then 1/2 else won t b true

theorem abort_gap (t : Tape I C S M K) (b : Bool) :
    |won t b false-abortWin t b| ≤ loss t b/2 := by
  cases h : forged t b with
  | false =>
    have he : out t b false = out t b true := by
      by_contra hn
      obtain ⟨s,e,he,hv⟩ := reduction t.vk t.verify t.extract t.dec t.enc t.sign b t.adversary hn
      simp [forged,he,hv] at h
    simp [abortWin,won,loss,h,he]
  | true =>
    simp only [abortWin,won,loss,h,ite_true]
    split <;> norm_num

variable [Fintype R] [Nonempty R]
noncomputable def abortRate (T : R → Tape I C S M K) :=
  (∑ r : R, ∑ b : Bool, abortWin (T r) b) / ((Fintype.card R : ℝ)*2)

theorem hop (T : R → Tape I C S M K) :
    |success T false-abortRate T| ≤ otsSuccess T/2 := by
  unfold success abortRate otsSuccess
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<Fintype.card R*2),← Finset.sum_sub_distrib]
  calc _ ≤ (∑ r : R, ∑ b : Bool, loss (T r) b / 2) / ((Fintype.card R : ℝ)*2) := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
             rw [← Finset.sum_sub_distrib]
             exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => abort_gap _ _)
       _ = _ := by simp_rw [← Finset.sum_div]; ring

theorem full (setup : R → Setup I C S M K) (adv : R → Multi I C S M) (dummy : M) (Q : ℕ) (hQ : 0<Q)
    (bound : ∀ r, bounded (adv r) Q) (N : ℕ) (hN : Q≤N) :
    letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
    |acceptRate setup adv N-acceptRate setup adv 0| ≤
      Q*|2*abortRate (draw setup adv dummy Q)-1| + Q*otsSuccess (draw setup adv dummy Q) := by
  letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  let T := draw setup adv dummy Q
  have changed : acceptRate setup adv N = acceptRate setup adv Q := by
    unfold acceptRate observed
    congr 1
    exact Finset.sum_congr rfl (fun r _ => congrArg bit (all_right _ _ _ _ _ (bound r) hN []).symm)
  rw [changed]
  have denom : (Fintype.card R : ℝ) ≠ 0 := by positivity
  have nq : (Q:ℝ) ≠ 0 := by positivity
  have hs : (Q:ℝ)*(2*success T false-1) = acceptRate setup adv Q-acceptRate setup adv 0 := by
    simp only [T,success,Fintype.sum_prod_type,sum_wins,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,acceptRate]
    field_simp; ring
  have gap := hop T
  have hh : |2*success T false-1| ≤ |2*abortRate T-1| + otsSuccess T := by
    calc _ ≤ |(2*success T false-1)-(2*abortRate T-1)| + |2*abortRate T-1| :=
          by simpa using abs_sub_le (2*success T false-1) (2*abortRate T-1) 0
         _ ≤ _ := by
          rw [show (2*success T false-1)-(2*abortRate T-1) = 2*(success T false-abortRate T) by ring,
            abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          linarith
  rw [← hs,abs_mul,abs_of_nonneg (by positivity : 0≤(Q:ℝ)),← mul_add]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
end Foundations.CHKTranscript
