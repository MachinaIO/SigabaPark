import Definitions.Def_Foundations_AKEOnlineDelivery

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEClockDomains
open AKEOnlineDelivery

theorem solution (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (left right : Session) (i j : ℕ)
    (rP rQ : W) (dn : Covers g.mac.msgLens (macBound g A.time n)) (dk : g.keyLen∈g.cipher.msgLens)
    (lk : s.registry.lookup left.user=some left.longTerm) (rk : s.registry.lookup right.user=some right.longTerm)
    (lp : left.phase=.leftWait rP) (rp : right.phase=.rightWait left.user rP rQ)
    (plen : left.user.length≤A.time) (qlen : right.user.length≤A.time) (np : rP.length=n) (nq : rQ.length=n)
    (ep : left.longTerm.enc.length=g.cipher.keyLen) (ap : left.longTerm.auth.length=g.mac.keyLen)
    (eq : right.longTerm.enc.length=g.cipher.keyLen) (aq : right.longTerm.auth.length=g.mac.keyLen)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M) :
    ∀ resp∈(dispatchTTP g n (request left.user right.user rP rQ) s).support, ∃ tq tp k,
      resp.1.output=pairWord tq tp right.user rQ ∧
      (∀ pre, deliverTo g n pre j right (ticketWord tq)=PMF.pure (completed pre j right (ticketWord tq) left.user k)) ∧
      (∀ pre, deliverTo g n pre i left (longTicket tp right.user rQ)=
        PMF.pure (completed pre i left (longTicket tp right.user rQ) right.user k)) := by
  exact AKEOnlineDelivery.delivered g A n s left right i j rP rQ dn dk lk rk lp rp plen qlen np nq ep ap eq aq he hm
