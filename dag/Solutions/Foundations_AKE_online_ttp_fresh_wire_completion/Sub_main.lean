import Definitions.Def_Foundations_AKEOnlineTicketOrigin

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEClockDomains
open AKEOnlineTicketOrigin

theorem solution (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (i : ℕ) (st : Session)
    (peer p q : W) (t : Ticket) (log : AKETicketMAC.Journal)
    (cover : Covers g.mac.msgLens (macBound g A.time n))
    (hp : peer.length≤A.time) (np : p.length≤n) (nq : q.length=n) (hc : t.cipher.length≤A.time)
    (unused : (message peer p q t.cipher,t.tag)∉log) (live : s.sessions[i]?=some st) :
    let goal := MAC.forgeryWins g.mac g.M st.longTerm.auth log (encodeTuple [message peer p q t.cipher,t.tag]) true
    (st.phase=.rightWait peer p q →
      ((step g n (3,encodeTuple [unary i,ticketWord t]) s).map finished) true ≤ goal) ∧
    (st.phase=.leftWait p →
      ((step g n (3,encodeTuple [unary i,longTicket t peer q]) s).map finished) true ≤ goal) := by
  exact AKEOnlineTicketOrigin.fresh g A n s i st peer p q t log cover hp np nq hc unused live
