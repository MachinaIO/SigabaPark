import Definitions.Def_Foundations_TripleIdealCipherChainCount


open Foundations.PermutationDomains Foundations.TripleIdealCipher

theorem solution {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] (ask : Ask K X) (q d : ℕ) :
    chainProbability ask q ≤ ((q^2*d : ℕ) : ℝ)/(Fintype.card K : ℝ)^3 +
      (Fintype.card X : ℝ)^2 * (Fintype.card K).choose d / (Fintype.card X : ℝ)^d := bound ask q d
