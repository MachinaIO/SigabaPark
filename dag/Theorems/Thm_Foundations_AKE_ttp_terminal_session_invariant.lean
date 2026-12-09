import Definitions.Def_Foundations_AKEOnlineTerminalSessions

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineDriver AKEOnlineTickets
open AKEOnlineCipherHybrid AKEOnlineBlindDelivery
open AKEOnlineTerminalSessions

theorem Foundations.AKE.ttp_terminal_session_invariant (g : Scheme) (T n : ℕ) (left right : Bool) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (r : W × Raw × List Record)
    (hr : r∈(A.runWith (deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Invariant r.2 := by
  exact AKEOnlineTerminalSessions.reachable g T n left right pf ideal A input r hr
