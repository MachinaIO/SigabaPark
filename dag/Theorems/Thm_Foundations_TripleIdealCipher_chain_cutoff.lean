import Definitions.Def_Foundations_TripleIdealCipherCutoff

open Foundations.PermutationDomains Foundations.TripleIdealCipher

theorem Foundations.TripleIdealCipher.chain_cutoff {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] (ask : Ask K X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    chainProbability ask q ≤ 17 * max (k/n) (Real.logb 2 n) * (q : ℝ)^2/k^3 + 1/k := by
  sorry
