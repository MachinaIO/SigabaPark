import Definitions.Def_Foundations_MerkleVisitLoopCost

open Foundations Foundations.MerkleVisitLoopCost SigabaNeo Foundations.MerkleVisitLoopRun

theorem solution : ∃ C : ℕ,0<C ∧ ∀ B g d : ℕ,
    (machine B g d).cost≤C*((B+1)*(d+1))^4 := by
  exact Foundations.MerkleVisitLoopCost.cost 
