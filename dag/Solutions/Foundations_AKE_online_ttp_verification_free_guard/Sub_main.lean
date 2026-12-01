import Definitions.Def_Foundations_AKETicketRefusal

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEJournalHost AKETicketJournal AKETicketMiss
open AKEWireCheck
open AKETicketRefusal

theorem solution (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    |((experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params) [true]).toReal -
      (((A.runWith (guarded g A.time n C pf ideal) (encodeTuple [params,[]])
        ((({},empty g),[]) : AKETicketGuard.Full g)).map Prod.fst) [true]).toReal| ≤
      prob (AKETicketGuard.monitor g n A C pf ideal false params) (fun r => r.2.2=true) := by
  exact AKETicketRefusal.gap g n A C pf ideal params
