import Definitions.Def_Foundations_MerklePuzzleBalancedCounterexample

open Foundations MerklePuzzleBalancedCounterexample

theorem Foundations.MerklePuzzle.balanced_quadratic_estimate_false
    (C minBlocks : ℕ) : ∃ n m, ∃ hn : 0<n, ∃ hl : n<m,
    minBlocks≤m ∧ (C : ℝ)*2/(n*n) < probability n m hn hl := by
  sorry
