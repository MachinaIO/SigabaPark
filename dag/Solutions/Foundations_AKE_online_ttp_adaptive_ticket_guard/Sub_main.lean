import Definitions.Def_Foundations_AKETicketGuard

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEJournalHost AKETicketMiss
open AKETicketGuard

theorem solution (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    |((experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params) [true]).toReal -
      (((monitor g n A C pf ideal true params).map Prod.fst) [true]).toReal| ≤
      prob (monitor g n A C pf ideal false params) (fun r => r.2.2=true) := by
  exact AKETicketGuard.gap g n A C pf ideal params
