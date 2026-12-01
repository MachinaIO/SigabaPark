import Definitions.Def_Foundations_SigmaActiveFiveCost

open Foundations Foundations.SigmaActiveFiveCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM ElGamalM.ElG EtMR
open SchnorrIDR IDRelayTape InlineFwd SigmaActiveFive CSM NonceRouteWorkspace

theorem solution :
∃ K d : ℕ,∀ (v : Parts) N L (A : Machine 5) (b : Bool),
    (machine v N L A (b,[])).cost≤K*(v.start.cost+v.answer.cost+N+L+A.cost+1)^d := by
  exact Foundations.SigmaActiveFiveCost.uniform
