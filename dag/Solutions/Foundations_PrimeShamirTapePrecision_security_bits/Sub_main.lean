import Definitions.Def_Foundations_PrimeShamirTapePrecision

open Foundations.PrimeShamirTapePrecision

theorem solution (q k s : ℕ) :
    (k:ENNReal)*((q:ENNReal)/2^bits q k s) ≤ 1/(2:ENNReal)^s := by
  exact error q k s
