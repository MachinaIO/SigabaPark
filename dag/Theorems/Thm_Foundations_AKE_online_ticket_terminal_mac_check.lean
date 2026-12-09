import Definitions.Def_Foundations_AKETicketMAC

open Foundations
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEClockDomains
open AKETicketMAC

theorem Foundations.AKE.online_ticket_terminal_mac_check (g : Scheme) (A : Machine 7) (n : ℕ)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (u : Keys) (peer p q : W) (t : Ticket)
    (hp : peer.length≤A.time) (hn : p.length≤n) (hm : q.length≤n) (hc : t.cipher.length≤A.time)
    (log : Journal) (fresh : (message peer p q t.cipher,t.tag)∉log) :
    ((read g u peer p q t).map Option.isSome) true ≤
      MAC.forgeryWins g.mac g.M u.auth log (encodeTuple [message peer p q t.cipher,t.tag]) true := by
  sorry
