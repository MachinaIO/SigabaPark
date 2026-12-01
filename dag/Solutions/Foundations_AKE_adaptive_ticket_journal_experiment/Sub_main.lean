import Definitions.Def_Foundations_AKEJournalHost

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal AKEWireCheck AKEClockDomains
open AKEJournalHost

theorem solution (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (ideal : Bool) (params : W) :
    experiment (driver g A.time n C) pf (uniformWord g.keyLen) static ideal A params =
      experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKEJournalHost.game g n A C pf ideal params
