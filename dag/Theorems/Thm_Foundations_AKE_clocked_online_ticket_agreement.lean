import Definitions.Def_Foundations_AKEClockDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib AKEPartner AKEOneFlows AKEOnlineTickets
open AKEClockDomains

theorem Foundations.AKE.clocked_online_ticket_agreement (g : Scheme) (A : Machine 7) (n : ℕ)
    (domain : Covers g.mac.msgLens (macBound g A.time n)) (keyDomain : g.keyLen∈g.cipher.msgLens)
    (p q rP rQ : W) (u v : Keys) (hp : p.length≤A.time) (hq : q.length≤A.time)
    (hr : rP.length≤n) (ht : rQ.length≤n)
    (eu : u.enc.length=g.cipher.keyLen) (au : u.auth.length=g.mac.keyLen)
    (ev : v.enc.length=g.cipher.keyLen) (av : v.auth.length=g.mac.keyLen)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M) :
    ∀ out∈(distribute g p q u v rP rQ).support,
      read g v p rP rQ out.2.1=PMF.pure (some out.1) ∧ read g u q rP rQ out.2.2=PMF.pure (some out.1) := by
  sorry
