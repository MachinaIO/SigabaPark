import Definitions.Def_Foundations_SealedTagIntegrityDriver

open Foundations
open SigabaNeo Cslib Turing Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire)
open SealedTagAppendTape (state)
open SealedTagPadExchange (Params)
open SealedTagPadDriver (width Inv config)
open Foundations.SealedTagIntegrityDriver

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1) :
    (machine p I k v n t A).cost≤charge (config p I k v n (core A).time) t*(30*(2*(A.time+2)^2*A.cost)) := by
  exact SealedTagIntegrityDriver.cost p I k v n t A
