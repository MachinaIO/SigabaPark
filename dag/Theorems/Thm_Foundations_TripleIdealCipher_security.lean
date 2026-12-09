import Definitions.Def_Foundations_TripleIdealCipher

open Foundations.PermutationDomains Foundations.TripleIdealCipher

/-- The full three-key EEE bound of Boneh–Shoup Theorem 4.13. -/
theorem Foundations.TripleIdealCipher.security :
  ∃ c₁ c₂ c₃ : ℕ, ∀ {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop),
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      c₁ * max (k/n) (Real.logb 2 n) * (q : ℝ)^2/k^3 +
      c₂ * (q : ℝ)^(2/3 : ℝ)/(k^(2/3 : ℝ)*n^(1/3 : ℝ)) + c₃/k := by
  sorry
