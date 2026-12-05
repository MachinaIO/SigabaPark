import Definitions.Def_Foundations_SigChallengeIDInitializedCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open SigChallengeIDHostState
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostDriver (driver)
open SigChallengeIDPhysicalHost (family)
open SigChallengeIDHostFamily (localPort)
open RejectionForward (work)
open SigChallengeIDInitializedCost

theorem solution (weak : Bool) (pw : W) (n L R V N : ℕ) (A : Machine 5) :
    let T := (driver A R V N).time
    let Y := 1+outputCap pw T n L+16*unitBound pw n L (packetCap T n)
    (SigChallengeIDHostExecution.machine weak pw n L R V N A).cost≤
      HashSignS.factK 8 2 (3^21+8)*Y^20*(4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  exact SigChallengeIDInitializedCost.cost weak pw n L R V N A
