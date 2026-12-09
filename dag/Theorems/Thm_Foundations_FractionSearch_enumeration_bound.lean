import Definitions.Def_Foundations_FractionSearch

open Foundations

theorem Foundations.FractionSearch.enumeration_bound (e : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    let out := FractionSearch.signedSearch e n
    (∀ r : ℚ, r ∈ out.1.map FractionSearch.signedValue ↔
        |(e:ℝ)/n-r| < 1/(2*(r.den:ℝ)^2)) ∧
      ((out.1.map FractionSearch.signedValue).toFinset.card : ℝ) ≤ 2*Real.logb 2 n ∧
      (out.2 : ℝ) ≤ 30*Real.logb 2 n+3 := by
  sorry
