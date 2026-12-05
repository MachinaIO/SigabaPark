import Definitions.Def_Foundations_TripleIdealCipherQueryRange

open Foundations.PermutationDomains Foundations.TripleIdealCipher

theorem Foundations.TripleIdealCipher.fractional_query_range {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop)
    (range : q^7*Fintype.card X ≤ (Fintype.card K)^7) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
      (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      (q:ℝ)^(2/3:ℝ)/(k^(2/3:ℝ)*n^(1/3:ℝ)) + 3/k := by
  sorry
