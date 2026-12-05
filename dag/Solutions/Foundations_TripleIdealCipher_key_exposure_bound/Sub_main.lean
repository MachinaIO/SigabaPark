import Definitions.Def_Foundations_TripleIdealCipherExposure

open Foundations.PermutationDomains Foundations.TripleIdealCipher

theorem solution {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop) :
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      ((q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2) / (Fintype.card K : ℝ)^3 := by
  exact exposure coins ask q test
