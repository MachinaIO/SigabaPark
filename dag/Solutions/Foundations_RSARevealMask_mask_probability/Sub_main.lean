import Definitions.Def_Foundations_RSARevealMask

open Foundations Foundations.RSARevealMask 


theorem solution (Q r : ℕ) (hr : r ≤ Q) :
    1 ≤ (2.72 : ℝ) * (Q+1) *
      ((Q : ℝ)^r / ((Q+1) * (Q+1)^r)) := by
  exact Foundations.RSARevealMask.probability Q r hr
