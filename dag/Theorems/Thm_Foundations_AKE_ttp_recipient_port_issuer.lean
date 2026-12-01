import Definitions.Def_Foundations_AKEOnlinePortHybrid

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEJournalHost AKETicketJournal AKEOnlineHybridIssuer AKETicketUserHybrid
open AKEOnlineCipherHybrid AKEWireCheck
open AKEOnlinePortHybrid

theorem Foundations.AKE.ttp_recipient_port_issuer (g : Scheme) (T n j : ℕ) (target : Keys) (b : Bool) (w : W) (s : Store) (book : Book)
    (dom : g.keyLen∈g.cipher.msgLens) (selected : At T j s target) :
    call g T n j (AKETicketCPA.oracle g target b) w s book =
      AKETicketUserHybrid.issuer g T n (AKETicketRecipientPort.stageIndex j b) w s book := by
  exact AKEOnlinePortHybrid.issuer_law g T n j target b w s book dom selected
