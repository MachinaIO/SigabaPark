import Definitions.Def_Foundations_AKETicketMAC

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEClockDomains
open AKETicketMAC

theorem solution (g : Scheme) (A : Machine 7) (n : ℕ)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (u : Keys) (k peer p q : W)
    (hp : peer.length≤A.time) (hn : p.length≤n) (hm : q.length≤n) (log : Journal) :
    issueAt g (MAC.signOracle g.mac g.M u.auth) u.enc k peer p q log=
      (issue g u k peer p q).map (fun t => (t,log++[(message peer p q t.cipher,t.tag)])) := by
  exact AKETicketMAC.issuing g A n cover u k peer p q hp hn hm log
