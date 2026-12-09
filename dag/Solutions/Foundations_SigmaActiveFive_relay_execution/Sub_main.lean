import Definitions.Def_Foundations_SigmaActiveFive

open Foundations Foundations.SigmaActiveFive
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR SchnorrIDR CSM NonceRouteWorkspace
variable {τ : Type}

theorem solution (v : Parts) (N L : ℕ) (A : Machine 5) (P : Proc) (h : Implements v A.time N L P)
    (init : IDRelayTape.S) (hi : good N init) (O : IDRelayTape.Host τ) (input : W) (u : τ) :
    (machine v N L A init).runWith O input u=
      (A.runWith (joint P L O) input (init,u)).map fun r => (r.1,r.2.2) := by
  exact Foundations.SigmaActiveFive.run v N L A P h init hi O input u
