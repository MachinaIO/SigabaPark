import Definitions.Def_Foundations_RSARevealMask

open Foundations Foundations.RSARevealMask 


theorem Foundations.RSARevealMask.mask_probability (Q r : ℕ) (hr : r ≤ Q) :
    1 ≤ (2.72 : ℝ) * (Q+1) *
      ((Q : ℝ)^r / ((Q+1) * (Q+1)^r)) := by
  sorry
