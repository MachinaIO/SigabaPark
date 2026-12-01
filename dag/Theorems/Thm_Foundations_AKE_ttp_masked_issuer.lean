import Definitions.Def_Foundations_AKEOnlineBlindIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineBlindDelivery AKEOnlinePublicJournal AKETicketUserHybrid AKEOnlineHybridIssuer
open AKETicketRecipientPort AKEOnlinePortHybrid AKETicketJournal
open AKEOnlineBlindIssuer

theorem Foundations.AKE.ttp_masked_issuer (g : Scheme) (T n j : ℕ) (target : Keys) (side : Bool) (w : W) (s : Store) (b : Book)
    (domain : g.keyLen∈g.cipher.msgLens) (selected : At T j s target) :
    let f := erase T j s
    ((AKETicketUserHybrid.driver g T n (stageIndex j side)).step (4,w) (s,b)).map (AKEOnlineBlindDelivery.project false f) =
      issuePublic g T n j (AKETicketCPA.oracle g target side) w (store f s,redact false b) := by
  exact AKEOnlineBlindIssuer.issuance g T n j target side w s b domain selected
