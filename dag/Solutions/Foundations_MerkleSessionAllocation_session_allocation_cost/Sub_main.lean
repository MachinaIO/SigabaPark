import Definitions.Def_Foundations_MerkleSessionAllocation

open Foundations
open Foundations.MerkleSessionAllocation SigabaNeo MerkleVisitLoopRun

theorem solution : ∃ C : ℕ,0<C ∧ ∀ (Q d h k g : ℕ),
    Q*(machine (width Q d h k) g d).cost ≤ Q*(C*((width Q d h k+1)*(d+1))^4) := by
  exact Foundations.MerkleSessionAllocation.cost 
