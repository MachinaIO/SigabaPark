import Definitions.Def_Foundations_AKEJournalHost

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal AKEWireCheck AKEClockDomains
open AKEJournalHost

theorem solution (g : Scheme) (T n : ℕ) (C : Context g T n) (b : Books g)
    (p q rP rQ : W) (u v : Keys) (z : W × Ticket × Ticket)
    (eu : u.enc.length=g.cipher.keyLen) (au : u.auth.length=g.mac.keyLen)
    (ev : v.enc.length=g.cipher.keyLen) (av : v.auth.length=g.mac.keyLen)
    (hp : p.length≤T) (hq : q.length≤T) (np : rP.length=n) (nq : rQ.length=n)
    (hz : z∈(distribute g p q u v rP rQ).support) :
    (registered g T n C b p q rP rQ u v z).val=add b.val p q rP rQ u v z := by
  exact AKEJournalHost.records g T n C b p q rP rQ u v z eu au ev av hp hq np nq hz
