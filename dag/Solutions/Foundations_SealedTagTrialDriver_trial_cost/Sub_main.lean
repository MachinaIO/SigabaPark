import Definitions.Def_Foundations_SealedTagTrialDriver

open Foundations
open SigabaNeo Cslib Turing EtMR
open SealedTagOneSignature (History W candidate)
open SealedTagAppendTape (state)
open SealedTagTrialPorts (Params host)
open Foundations.SealedTagTrialDriver

theorem solution (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ) :
    (machine p A R v n t j).cost≤charge (config p A R v n t j)*((2*n+2+29)*(2*(A.time+2)^2*A.cost)) := by
  exact SealedTagTrialDriver.cost p A R v n t j
