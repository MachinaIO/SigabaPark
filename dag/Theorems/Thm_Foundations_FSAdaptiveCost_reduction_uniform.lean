import Definitions.Def_Foundations_FSAdaptiveCost

open Foundations
open SigabaNeo ROM MerkleBounds FSOnePortClient
open Foundations.FSAdaptiveCost

theorem Foundations.FSAdaptiveCost.reduction_uniform  : ∃ C d : ℕ,∀ i : Input,(FSAdaptiveBits.adversary i.w i.K i.A i.k).cost≤C*(size i+1)^d := by sorry
