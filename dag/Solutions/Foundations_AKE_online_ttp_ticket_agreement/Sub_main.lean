import Definitions.Def_Foundations_AKEOnlineTickets

open Foundations
open SigabaNeo Cslib AKEPartner
open AKEOnlineTickets

theorem solution (g : Scheme) (p q : W) (u v : Keys) (rP rQ : W)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M)
    (hu : admissible g u q rP rQ) (hv : admissible g v p rP rQ) :
    ∀ out ∈ (distribute g p q u v rP rQ).support,
      read g v p rP rQ out.2.1=PMF.pure (some out.1) ∧
      read g u q rP rQ out.2.2=PMF.pure (some out.1) := by
  exact AKEOnlineTickets.agreement g p q u v rP rQ he hm hu hv
