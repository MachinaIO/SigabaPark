import Definitions.Def_Foundations_FDHRuntimeCost

open Foundations FDHRuntimeCost
open SigabaNeo SigabaNeo.Inline Cslib ROM MerkleBounds FDHRuntimeDriver
open GGMRoutine CSM NonceRouteWorkspace
open Foundations.FDHRuntimeCost

/-- A single polynomial charges the dynamic TDF driver, all compiled port descriptions, input initialization and the candidate decoder across all parameter choices. -/
theorem Foundations.FDHRuntimeCost.uniformCost : ∃ K d : ℕ,∀ x : Args,
    (FDHRuntimeInverter.machine x.init x.M x.A x.U x.S x.L).cost≤K*(width x+1)^d := by sorry
