import Definitions.Def_Foundations_BottomCipher_Bound

open Foundations.BottomCipher Foundations.EncodedPRF

theorem Foundations.BottomCipher.ideal_prf_bound {K B R : Type} [Fintype K] [DecidableEq K] [Fintype B] [Nonempty B]
    [AddCommGroup B] [DecidableEq B] [Fintype R] [Nonempty R]
    (a : R → Attack K B) (Q : ℕ)
    (h : ∀ r P F, (transcript (reply P) (a r F)).2.length ≤ Q) :
    |(∑ r, realRate (a r)) / Fintype.card R - (∑ r, idealRate (a r)) / Fintype.card R| ≤
      2*Q / (Fintype.card B : ℝ) := by sorry
