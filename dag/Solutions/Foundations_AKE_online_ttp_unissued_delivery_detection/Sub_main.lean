import Definitions.Def_Foundations_AKETicketMiss

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKETicketJournal
open AKETicketMiss

theorem solution {g : Scheme} (n i : ℕ) (st : Session) (w : W) (s : AKEJournalHost.Host g)
    (a : Attempt) (live : s.1.sessions[i]?=some st) (sub : pending n i st w=some a)
    (miss : s.2.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none) :
    missing n (3,encodeTuple [unary i,w]) s=some a := by
  exact AKETicketMiss.detect n i st w s a live sub miss
