import Definitions.Def_Foundations_IDClosedRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.IDClosedRewind Foundations.SchnorrID.SimN

/-- Direct cost for the compiled machine. -/
theorem solution (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) (F : Machine) :
    (inverter p ℓ w A F).cost ≤ 500000*101000000*(costK*A.cost*(w+ℓ+1)^costE)*F.cost := by
  exact Foundations.IDClosedRewind.cost p ℓ w A F
