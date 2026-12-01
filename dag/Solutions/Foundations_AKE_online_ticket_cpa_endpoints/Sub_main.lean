import Definitions.Def_Foundations_AKETicketCPA

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets
open AKETicketCPA

theorem solution (g : Scheme) (u v : Keys) (p q rP rQ : W) (domain : g.keyLen∈g.cipher.msgLens) :
    hybrid g (oracle g u false) (oracle g v false) u.auth v.auth p q rP rQ=distribute g p q u v rP rQ ∧
    hybrid g (oracle g u true) (oracle g v true) u.auth v.auth p q rP rQ=
      ((issue g v (dummy g) p rP rQ).bind fun tq => (issue g u (dummy g) q rP rQ).map fun tp => (tq,tp)).bind
        (fun pair => (uniformWord g.keyLen).map fun k => (k,pair)) := by
  exact AKETicketCPA.endpoints g u v p q rP rQ domain
