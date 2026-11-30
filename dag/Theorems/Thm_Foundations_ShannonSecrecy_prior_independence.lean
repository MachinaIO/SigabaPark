import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem Foundations.ShannonSecrecy.prior_independence {M C : Type} (L : M → PMF C) (μ : PMF M) :
    (Perfect L → Independent μ L) ∧
    ((∀ m, μ m ≠ 0) → Independent μ L → Perfect L) := by
  sorry
