import Definitions.Def_Foundations_BottomCipher_Coupling

/-! # The two-bad-keys bound for HMAC's bottom compression function -/
namespace Foundations.BottomCipher
open Cslib Foundations.EncodedPRF
variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [Nonempty B]
  [AddCommGroup B] [DecidableEq B]

def score (v : Bool) : ℝ := if v then 1 else 0

noncomputable def realRate (a : Attack K B) : ℝ :=
  (∑ k : B, ∑ z : Coins K B, score (transcript (reply z.1) (a (std z.1 k))).1) /
    ((Fintype.card B : ℝ)*Fintype.card (Coins K B))

noncomputable def idealRate (a : Attack K B) : ℝ :=
  (∑ k : B, ∑ z : Coins K B, score (transcript (reply z.1) (a z.2)).1) /
    ((Fintype.card B : ℝ)*Fintype.card (Coins K B))

theorem loss (a : Attack K B) (Q : ℕ)
    (bound : ∀ P F, (transcript (reply P) (a F)).2.length ≤ Q) :
    |realRate a - idealRate a| ≤ 2*Q / (Fintype.card B : ℝ) := by
  classical
  let d (k : B) (z : Coins K B) :=
    score (transcript (reply (plant z.1 z.2 k)) (a z.2)).1 -
    score (transcript (reply z.1) (a z.2)).1
  have hk (k : B) : (∑ z : Coins K B, score (transcript (reply z.1) (a (std z.1 k))).1) =
      ∑ z : Coins K B, score (transcript (reply (plant z.1 z.2 k)) (a z.2)).1 := by
    rw [← (switch (K := K) k).sum_comp (fun z => score (transcript (reply z.1) (a (std z.1 k))).1)]
    apply Finset.sum_congr rfl; intro z _
    change score (transcript (reply (plant z.1 z.2 k)) (a (std (plant z.1 z.2 k) k))).1 = _
    rw [std_plant]
  have point (z : Coins K B) (k : B) :
      |d k z| ≤ if k ∈ keys z.1 z.2 a then 1 else 0 := by
    split_ifs with h
    · unfold d score; split_ifs <;> norm_num
    · rw [show d k z = 0 from sub_eq_zero.mpr (congrArg score (trace_safe _ _ _ _ h))]; simp
  have col (z : Coins K B) : ∑ k : B, |d k z| ≤ 2*(Q : ℝ) := by
    calc _ ≤ ∑ k : B, (if k ∈ keys z.1 z.2 a then (1:ℝ) else 0) := Finset.sum_le_sum fun k _ => point z k
         _ = ((keys z.1 z.2 a).toFinset.card : ℝ) := by simp; congr 1; ext x; simp
         _ ≤ ((keys z.1 z.2 a).length : ℝ) := by exact_mod_cast List.toFinset_card_le _
         _ ≤ _ := by rw [length_keys]; exact_mod_cast Nat.mul_le_mul_left 2 (bound z.1 z.2)
  have total : |∑ k : B, ∑ z : Coins K B, d k z| ≤ (Fintype.card (Coins K B) : ℝ)*(2*Q) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ z : Coins K B, |∑ k : B, d k z| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _z : Coins K B, (2*(Q:ℝ)) := Finset.sum_le_sum fun z _ =>
           (Finset.abs_sum_le_sum_abs _ _).trans (col z)
         _ = _ := by simp
  unfold realRate idealRate
  simp_rw [hk]
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [abs_div,abs_of_pos (by positivity : 0 < (Fintype.card B : ℝ)*Fintype.card (Coins K B))]
  apply (div_le_iff₀ (by positivity)).mpr
  convert total using 1
  field_simp

end Foundations.BottomCipher
