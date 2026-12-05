import Definitions.Def_Foundations_AKEOnlineRegisteredJournal

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineDriver AKEOnlineTickets AKETicketJournal
open AKEOnlinePublicJournal AKEOnlineCipherHybrid AKEOnlineHybridIssuer AKEWireCheck
open AKEOnlineBlindDelivery
open AKEOnlineRegisteredJournal

theorem Foundations.AKE.ttp_registered_session_and_journal (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (z : W × Raw × List Record)
    (hz : z∈(A.runWith (deliver (AKETicketUserHybrid.driver g T n stage) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Good z.2.1 := by
  exact AKEOnlineRegisteredJournal.reachable g T n stage pf ideal A input z hz
