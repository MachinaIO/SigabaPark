import Definitions.Def_Foundations_DecayBudget

open Foundations SigabaNeo Cslib.Probability.PMF DecayBudget

theorem Foundations.DecayBudget.negligible_criterion (f : ℕ → ℝ) :
    Small f ↔ ∀ d : ℝ, 0 < d → Filter.Tendsto (fun n : ℕ => f n * (n : ℝ)^d) Filter.atTop (nhds 0) := by
  sorry
