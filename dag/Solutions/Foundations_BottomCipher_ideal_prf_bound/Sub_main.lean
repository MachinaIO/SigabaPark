import Definitions.Def_Foundations_BottomCipher_Bound

open Foundations.BottomCipher Foundations.EncodedPRF

theorem solution {K B R : Type} [Fintype K] [DecidableEq K] [Fintype B] [Nonempty B]
    [AddCommGroup B] [DecidableEq B] [Fintype R] [Nonempty R]
    (a : R → Attack K B) (Q : ℕ)
    (h : ∀ r P F, (transcript (reply P) (a r F)).2.length ≤ Q) :
    |(∑ r, realRate (a r)) / Fintype.card R - (∑ r, idealRate (a r)) / Fintype.card R| ≤
      2*Q / (Fintype.card B : ℝ) := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (Fintype.card R : ℝ)),← Finset.sum_sub_distrib]
  apply (div_le_iff₀ (by positivity)).mpr
  calc _ ≤ ∑ r, |realRate (a r) - idealRate (a r)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _r : R, 2*(Q:ℝ)/(Fintype.card B : ℝ) := Finset.sum_le_sum fun r _ => loss (a r) Q (h r)
       _ = _ := by simp [mul_comm]
