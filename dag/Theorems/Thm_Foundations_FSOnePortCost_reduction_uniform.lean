import Definitions.Def_Foundations_FSOnePortCost

open Foundations
open SigabaNeo MerkleBounds CSM MRoutine EtMR FSOnePortClient NonceRouteWorkspace
open Foundations.FSOnePortCost

theorem Foundations.FSOnePortCost.reduction_uniform  : ∃ C d : ℕ,∀ i : Input,(machine i.K i.A).cost≤C*(size i+1)^d := by sorry
