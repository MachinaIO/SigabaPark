import Definitions.Def_Foundations_FSSharedClock

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog CSM MRoutine EtMR NonceRouteWorkspace MerkleBounds ROMStatefulDriver
open Foundations.FSSharedClock

theorem solution  (f : F) (D : Machine 2) (out : ℕ) :
    (ROMStatefulDriver.machine f D out (FSSharedRoutes.state ROM.empty)).cost ≤
      (RedJointCost.factorFor 2 0*(2*scale f D out+(scale f D out^2)^2)^20+6)*InlineFwd.wsFactor 3*D.cost := by
  classical
  exact FSSharedClock.bound f D out
