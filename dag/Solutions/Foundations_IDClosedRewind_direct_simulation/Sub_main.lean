import Definitions.Def_Foundations_IDClosedRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.IDClosedRewind Foundations.SchnorrID

/-- Direct simulation for the compiled machine. -/
theorem solution (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) (y : List Bool) (hy : y.length=w) :
    Nonempty (MachSim A (input p y) y ℓ (source p ℓ A) (mark p ℓ A) (clock p ℓ w A)) := by
  exact Foundations.IDClosedRewind.simulation p ℓ w A y hy
