import Definitions.Def_Foundations_SigChallengeIDHostCertificate

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib MRoutine
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostFamily
open RejectionForward (work)
open SigChallengeIDHostCertificate

theorem solution (weak : Bool) (pw aw : W) (n L B R V N U : ℕ) (A : Machine 5) :
    (machine weak pw aw n L B R V N U A).cost ≤
      HashSignS.factK 8 2 (3^21+1)*(1+U+16*component pw aw n L B)^20*
      (4*(V+N+QFetchU.factor 5 0 R*A.cost+39)^7) := by
  exact SigChallengeIDHostCertificate.cost weak pw aw n L B R V N U A
