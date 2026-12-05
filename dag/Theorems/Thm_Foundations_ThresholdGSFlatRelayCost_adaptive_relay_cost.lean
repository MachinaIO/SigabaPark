import Definitions.Def_Foundations_ThresholdGSFlatRelayCost

open Foundations
open Foundations.ThresholdGSFlatRelayCost
open SigabaNeo MerkleBounds CSM MRoutine EtMR ThresholdGSFlatRelay NonceRouteWorkspace
open Foundations.ThresholdGSFlatRelayCost

theorem Foundations.ThresholdGSFlatRelayCost.adaptive_relay_cost : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSFlatRelayCost.Inputs,(machine i.P i.A i.L).cost≤K*(Foundations.ThresholdGSFlatRelayCost.size i+1)^d := by
  sorry
