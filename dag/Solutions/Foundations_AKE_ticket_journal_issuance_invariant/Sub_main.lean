import Definitions.Def_Foundations_AKETicketJournal

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKETicketJournal

theorem solution (g : Scheme) (p q rP rQ : W) (u v : Keys) (b : Book)
    (prior : Sound g b) (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M)
    (hu : admissible g u q rP rQ) (hv : admissible g v p rP rQ)
    (z : W × Ticket × Ticket) (hz : z∈(distribute g p q u v rP rQ).support) :
    Sound g (add b p q rP rQ u v z) := by
  exact AKETicketJournal.preserve g p q rP rQ u v b prior he hm hu hv z hz
