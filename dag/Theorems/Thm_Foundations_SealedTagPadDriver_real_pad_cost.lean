import Definitions.Def_Foundations_SealedTagPadDriver

open Foundations
open SigabaNeo Cslib Turing EtMR NonceRouteWorkspace
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state)
open SealedTagTrialSpace (Safe rowCap historyCap)
open SealedTagPadExchange (Params)
open Foundations.SealedTagPadDriver

theorem Foundations.SealedTagPadDriver.real_pad_cost (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (A : Machine 1) :
    (machine p I k v n A).cost≤charge (config p I k v n A.time)*A.cost := by
  sorry
