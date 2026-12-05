import Definitions.Def_Foundations_IdealCipherWhitening

open Foundations.PermutationDomains Foundations.IdealCipherWhitening

/-- EX security (Theorem 4.14) with separate query budgets and correlated whitening pads. -/
theorem Foundations.IdealCipherWhitening.security {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype C]
    (coins : PMF C) (pads : PMF (X × X)) (ask : C → Ask (Option K) X)
    (test : C → List (Entry (Option K) X) → Prop) (q qs qi m : ℕ)
    (hp : PadBound pads m) (hl : ∀ c, Limited (ask c) q qs qi) :
    |(∑ c, (coins c).toReal * idealGame (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame pads (ask c) q (test c))| ≤
      2 * qs * qi / ((Fintype.card K : ℝ)*m) := by
  sorry
