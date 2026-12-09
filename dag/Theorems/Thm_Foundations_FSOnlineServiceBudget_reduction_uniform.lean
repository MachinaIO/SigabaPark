import Definitions.Def_Foundations_FSOnlineServiceBudget

open Foundations
open Cslib SigabaNeo ROM GlueP GGMHM MerkleBounds FSOnlineTerminalTape Yao.PrepWriter Cascade.PacketRoute
open Foundations.FSOnlineServiceBudget

theorem Foundations.FSOnlineServiceBudget.reduction_uniform  : ∃ C d : ℕ,∀ (h : ROM.Params) (A : Machine 1),
    FSOnlineServiceBudget.budget h A≤C*(h.maxInput+h.outLen+A.cost+2)^d := by sorry
