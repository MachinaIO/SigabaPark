import Definitions.Def_Foundations_IBESelectiveGrowth

open Foundations Foundations.IBESelectiveGrowth
open IBEBirthdayGrowth

theorem Foundations.IBESelectiveGrowth.asymptotic_transfer (adaptive selective : ℕ → ℚ) (q N : ℕ → ℕ)
    (poly : PolyBound q) (large : SuperPoly N) (small : Negligible selective)
    (loss : ∀ l, |adaptive l| ≤ q l*|selective l| + ((q l).choose 2 : ℚ)/(N l : ℚ)) :
    Negligible adaptive := by
  sorry
