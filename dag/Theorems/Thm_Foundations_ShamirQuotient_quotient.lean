import Definitions.Def_Foundations_ShamirQuotient

open Foundations.ShamirQuotient SigabaNeo.Lattices.Algo

theorem Foundations.ShamirQuotient.quotient (W : ℕ) :
    (machine W).cost ≤ bound W ∧
    ∀ R d : ℕ, R < 2^W → d < 2^W → 0 < d →
      (machine W).run (toBits W R ++ toBits W d) = PMF.pure (toBits (K W) (R/d)) := by
  sorry
