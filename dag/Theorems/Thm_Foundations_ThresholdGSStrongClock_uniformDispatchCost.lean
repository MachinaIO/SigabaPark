import Definitions.Def_Foundations_ThresholdGSStrongClock

open Foundations Foundations.ThresholdGSStrongClock
open SigabaNeo SigabaNeo.Tape.Prog CSM MRoutine EtMR NonceRouteWorkspace MerkleBounds
open ROMStatefulDriver

theorem Foundations.ThresholdGSStrongClock.uniformDispatchCost : ∃ C d : ℕ,∀ i : Inputs,
    (ThresholdGSStrongOrdinary.reducer i.f i.A i.nin i.out).cost ≤ C*(measure i+1)^d := by
  sorry
