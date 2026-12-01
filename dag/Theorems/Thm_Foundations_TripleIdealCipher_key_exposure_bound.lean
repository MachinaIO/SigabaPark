import Definitions.Def_Foundations_TripleIdealCipher

open Foundations.PermutationDomains Foundations.TripleIdealCipher

/-- A concrete bound for 3E based on exposure of all three distinct keys. -/
theorem Foundations.TripleIdealCipher.key_exposure_bound {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop) :
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      ((q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2) / (Fintype.card K : ℝ)^3 := by
  sorry
