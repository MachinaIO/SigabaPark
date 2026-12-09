import Definitions.Def_Foundations_MerkleSessionAllocation

open Foundations
open Foundations.MerkleSessionAllocation SigabaNeo MerkleVisitLoopRun

theorem Foundations.MerkleSessionAllocation.session_allocation_cost : ∃ C : ℕ,0<C ∧ ∀ (Q d h k g : ℕ),
    Q*(machine (width Q d h k) g d).cost ≤ Q*(C*((width Q d h k+1)*(d+1))^4) := by
  sorry
