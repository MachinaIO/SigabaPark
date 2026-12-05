import Definitions.Def_Foundations_FSPhysicalForkCost

open Foundations
open SigabaNeo GGMHM FSPhysicalFork MerkleBounds
open Foundations.FSPhysicalForkCost

theorem Foundations.FSPhysicalForkCost.reduction_uniform  : ∃ C d : ℕ,∀ (n r ℓ : ℕ) (M : Machine),
    (FSPhysicalFork.machine n r ℓ M).cost≤C*(n+r+ℓ+M.cost+1)^d := by sorry
