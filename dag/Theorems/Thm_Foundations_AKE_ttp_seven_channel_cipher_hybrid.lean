import Definitions.Def_Foundations_AKEOnlineCipherHybrid

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKEJournalHost AKEOnlineHybridIssuer AKETicketMiss
open AKEOnlineCipherHybrid

theorem Foundations.AKE.ttp_seven_channel_cipher_hybrid (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    (A.runWith (AKETicketRefusal.guarded g A.time n C pf ideal) (encodeTuple [params,[]])
      ((({},empty g),[]) : AKETicketGuard.Full g)).map Prod.fst=
      experiment (machine g A.time n false false) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKEOnlineCipherHybrid.experiment_eq g n A C pf ideal params
