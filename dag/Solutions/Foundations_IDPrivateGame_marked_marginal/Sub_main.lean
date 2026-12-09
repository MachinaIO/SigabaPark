import Definitions.Def_Foundations_IDPrivateGame

open Foundations
open SigabaNeo Cslib Turing IDHostCircuit IDPrivateCapacity IDPrivateInterpreter IDPrivateDelivery
open IDRepeatedHost (State Store publicHost ordinary real initial mark)
open Foundations.IDPrivateGame

/-- The marked native machine is chosen before honest key generation. Its terminal law is the marked marginal of the original repeated identification game. -/
theorem solution {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ID.exp p I ID.Attack.eavesdropping (machine j p I A)=(real r p I A).map (fun a => (a.1,a.2.2 j)) := by
  exact Foundations.IDPrivateGame.game j p I A
