import Definitions.Def_Foundations_IBEBirthdayGrowth

open Foundations Foundations.IBEBirthdayGrowth


theorem Foundations.IBEBirthdayGrowth.negligible_correction (q N : ℕ → ℕ) (hq : PolyBound q) (hN : SuperPoly N) :
    ∀ c, ∃ T, ∀ l≥T, ((q l).choose 2 : ℚ)/(N l : ℚ) < 1/(l:ℚ)^c := by
  sorry
