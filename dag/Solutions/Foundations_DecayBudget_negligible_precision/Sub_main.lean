import Definitions.Def_Foundations_DecayBudget

open Foundations SigabaNeo Cslib.Probability.PMF DecayBudget

theorem solution (f : ℕ → ℝ) (d : ℝ) (bits : ℕ) (h : Small f) (hd : 0 < d) :
    ∀ᶠ n : ℕ in Filter.atTop, |f n| * (n : ℝ)^d < 1 / 2^bits := by
  exact precision f d bits h hd
