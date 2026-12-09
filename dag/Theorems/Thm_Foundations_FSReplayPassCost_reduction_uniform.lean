import Definitions.Def_Foundations_FSReplayPassCost

open Foundations
open Cslib SigabaNeo ROM IDReplayNative
open Foundations.FSReplayPassCost

theorem Foundations.FSReplayPassCost.reduction_uniform  : ∃ K : ℕ,∀ (A : Machine 2) (w : Word),
    (IDReplayNative.machine A (FSReplayPass.bound A w)).cost ≤ K*(A.cost+w.length+1) := by sorry
