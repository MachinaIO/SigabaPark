import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution (s cost : ℕ) (u v e k c L : ℝ)
    (hhyb : |u-v| ≤ L*e + 2*k + c)
    (hbudget : (2:ℝ)^s * (3*(L*e)^2 + 12*k^2 + 3*c^2) ≤ cost) :
    IndistBits s cost u v := by
  have hs := sq_le_sq' (by linarith [neg_abs_le (u-v)] : -(L*e+2*k+c) ≤ u-v)
    ((le_abs_self (u-v)).trans hhyb)
  have ht : (u-v)^2 ≤ 3*(L*e)^2 + 12*k^2 + 3*c^2 := by
    nlinarith [sq_nonneg (L*e-2*k),sq_nonneg (L*e-c),sq_nonneg (2*k-c)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hbudget
