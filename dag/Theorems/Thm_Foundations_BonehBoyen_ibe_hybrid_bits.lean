import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.ibe_hybrid_bits (s cost : ℕ) (u v e k c L : ℝ)
    (hhyb : |u-v| ≤ L*e + 2*k + c)
    (hbudget : (2:ℝ)^s * (3*(L*e)^2 + 12*k^2 + 3*c^2) ≤ cost) :
    IndistBits s cost u v := by sorry
