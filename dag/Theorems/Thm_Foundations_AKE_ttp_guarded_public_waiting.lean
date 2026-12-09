import Definitions.Def_Foundations_AKEOnlineTerminalView

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineClassifier AKEOnlinePublicIssuer AKEOnlineReachableView AKEOnlineCipherHybrid AKETicketJournal
open AKEOnlineTerminalView

theorem Foundations.AKE.ttp_guarded_public_waiting (g : Scheme) (T n : ℕ) (left right : Bool) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (z : W × Raw × List Record)
    (hz : z∈(A.runWith (deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Good z.2.1.1 := by
  exact AKEOnlineTerminalView.reachable g T n left right pf ideal A input z hz
