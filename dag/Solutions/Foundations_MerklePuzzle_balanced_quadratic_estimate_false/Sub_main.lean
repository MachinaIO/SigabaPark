import Definitions.Def_Foundations_MerklePuzzleBalancedCounterexample

open Foundations MerklePuzzleBalancedCounterexample

theorem solution
    (C minBlocks : ℕ) : ∃ n m, ∃ hn : 0<n, ∃ hl : n<m,
    minBlocks≤m ∧ (C : ℝ)*2/(n*n) < probability n m hn hl := by
  exact MerklePuzzleBalancedCounterexample.arbitrary C minBlocks
