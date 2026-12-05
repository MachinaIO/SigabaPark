import Definitions.Def_Foundations_TripleIdealCipherChains

open Foundations.PermutationDomains Foundations.TripleIdealCipher

/-- Three-chain probability in the independent public-cipher game, for every occupancy cutoff d. -/
theorem Foundations.TripleIdealCipher.three_chain_probability {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] (ask : Ask K X) (q d : ℕ) :
    chainProbability ask q ≤ ((q^2*d : ℕ) : ℝ)/(Fintype.card K : ℝ)^3 +
      (Fintype.card X : ℝ)^2 * (Fintype.card K).choose d / (Fintype.card X : ℝ)^d := by
  sorry
