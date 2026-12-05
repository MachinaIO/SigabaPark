import Definitions.Def_Foundations_SubsetSumCompiled

open Foundations SigabaNeo Cslib Cslib.Probability.PMF Foundations.SubsetSumProjection Foundations.SubsetSumDecoder Foundations.SubsetSumDyadic Foundations.SubsetSumUnits Foundations.SubsetSumCompiled
open scoped BigOperators

theorem Foundations.SubsetSumGenerator.compiled_search_cost {n q : ℕ} [NeZero q] (w : ℕ) (A : Machine) (k : ℕ) (c : Coins n q (BitString A.time))
    (flip : Bool) (masks : Fin k → BitString n) :
    (machine w A k c flip masks).cost ≤ costBound w n k A := by
  sorry
