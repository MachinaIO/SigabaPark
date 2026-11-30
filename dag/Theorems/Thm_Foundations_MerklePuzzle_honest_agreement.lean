import Definitions.Def_Foundations_MerklePuzzle

open Foundations.MerklePuzzle

theorem Foundations.MerklePuzzle.honest_agreement
    {K M I : Type} [Fintype K] [DecidableEq M] (E : K → Equiv.Perm M) (zero : M)
    (label secret : I → M) (key : I → K) (perm : Equiv.Perm I) (j : I) :
    let p := publicPuzzle E zero label secret key perm j
    bob E zero p = some (label (perm j), secret (perm j)) ↔
      ∀ k, (E k).symm p.2.2 = zero → k = key (perm j) := by
  sorry
