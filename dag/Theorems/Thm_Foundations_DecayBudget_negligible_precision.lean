import Definitions.Def_Foundations_DecayBudget

open Foundations SigabaNeo Cslib.Probability.PMF DecayBudget

theorem Foundations.DecayBudget.negligible_precision (f : ℕ → ℝ) (d : ℝ) (bits : ℕ) (h : Small f) (hd : 0 < d) :
    ∀ᶠ n : ℕ in Filter.atTop, |f n| * (n : ℝ)^d < 1 / 2^bits := by
  sorry
