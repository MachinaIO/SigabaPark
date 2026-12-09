import Definitions.Def_Foundations_MerkleVisitLoopCost

open Foundations Foundations.MerkleVisitLoopCost SigabaNeo Foundations.MerkleVisitLoopRun

theorem Foundations.MerkleVisitLoopCost.uniform_whole_path_cost : ∃ C : ℕ,0<C ∧ ∀ B g d : ℕ,
    (machine B g d).cost≤C*((B+1)*(d+1))^4 := by
  sorry
