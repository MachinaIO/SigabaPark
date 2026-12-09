import Definitions.Def_Foundations_FSClockDispatch

open Foundations
open Cslib SigabaNeo FSRandomDispatch FSDispatchCost
open Foundations.FSClockDispatch

theorem solution  {ops : ℕ} (port : Fin ops) (A : Machine ops) :
    (machine (Nat.clog 2 (A.time+1)) port A).cost ≤ 4000*(A.time+2)^4*A.cost := by
  apply FSClockDispatch.uniform <;> assumption
