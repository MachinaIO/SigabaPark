import Definitions.Def_Foundations_FSOnePortCost

open Foundations
open SigabaNeo MerkleBounds CSM MRoutine EtMR FSOnePortClient NonceRouteWorkspace
open Foundations.FSOnePortCost

theorem solution  : ∃ C d : ℕ,∀ i : Input,(machine i.K i.A).cost≤C*(size i+1)^d := by
  apply FSOnePortCost.uniform <;> assumption
