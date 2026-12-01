import Definitions.Def_Foundations_AKEOnlineHybridIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKEJournalHost
open AKEOnlineHybridIssuer

theorem solution (g : Scheme) (T n : ℕ) (C : Context g T n) (w : W) (s : Store) (b : Books g) :
    (issuance g T n C w s b).map forget=issueWith g T n (distribute g) w s b.val := by
  exact AKEOnlineHybridIssuer.genuine g T n C w s b
