import Definitions.Def_Foundations_AKEOnlineCPAClient

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineBlindDelivery AKEOnlineBlindIssuer AKEOnlineBlindEnrollment AKETicketUserHybrid
open AKEOnlineCipherHybrid AKEOnlinePortHybrid AKEOnlinePublicJournal AKETicketMiss
open AKEOnlineCPAClient

theorem Foundations.AKE.ttp_masked_seven_channel_step (g : Scheme) (T n j : ℕ) (hj : j≤T) (side : Bool) (k : Keys) (q : Fin 7 × W) (s : Raw)
    (domain : g.keyLen∈g.cipher.msgLens) (target : At T j s.1 k)
    (registered : AKEOnlineRegisteredJournal.Good s) (unique : determines false s.1.registry) :
    (((AKETicketUserHybrid.driver g T n (AKETicketRecipientPort.stageIndex j side)).step q s).map (output T j)) =
      handler g T n j (AKETicketCPA.oracle g k side) q (expose T j s) := by
  exact AKEOnlineCPAClient.step g T n j hj side k q s domain target registered unique
