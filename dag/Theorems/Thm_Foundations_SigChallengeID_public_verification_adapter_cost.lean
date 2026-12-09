import Definitions.Def_Foundations_SigChallengeIDPublicCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine HashSignS EtMR ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDPublicMachine (capacity family driver)
open MerkleBounds
open SigChallengeIDPublicCost

theorem Foundations.SigChallengeID.public_verification_adapter_cost (M : Machine) (pw : W) (skip V L : ℕ) (A : Machine 2) :
    let D := driver A V
    let C := count pw skip V D.time L M.cost
    let Y := 2+L+6*unitBound C+3^45*M.cost^2
    (SigChallengeIDPublicMachine.machine M pw skip V L A).cost ≤
      HashSignS.factK 3 1 1*Y^20*((2*V+39)*(2*(A.time+2)^2*A.cost)) := by
  sorry
