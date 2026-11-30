import Definitions.Def_Foundations_MerklePuzzle

open Foundations.MerklePuzzle

theorem solution
    {K M I : Type} [Fintype K] [DecidableEq M] (E : K → Equiv.Perm M) (zero : M)
    (label secret : I → M) (key : I → K) (perm : Equiv.Perm I) (slots : List I) (j : I) :
    let p := publicPuzzle E zero label secret key perm j
    (aliceQueries zero label secret key perm slots).length = 3*slots.length ∧
      (bobQueries E zero p).length = Fintype.card K + (if (bob E zero p).isSome then 2 else 0) := by
  intro p
  constructor
  · simp [aliceQueries,List.length_flatMap,Nat.mul_comm]
  · unfold bobQueries bob
    split <;> simp
