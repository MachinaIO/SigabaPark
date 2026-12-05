import Definitions.Def_Foundations_AKETicketRefusal

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEJournalHost AKETicketJournal AKETicketMiss
open AKEWireCheck
open AKETicketRefusal

theorem solution (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (s : Host g) (a : Attempt)
    (miss : missing n q s=some a) (r : Event × Host g) (hr : r∈(AKEJournalHost.step g T n C q s).support)
    (failed : r.1.finished.isSome=false) : r=denied s a := by
  exact AKETicketRefusal.aborts g T n C q s a miss r hr failed
