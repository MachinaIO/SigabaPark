import Definitions.Def_Foundations_AKEClockDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib AKEPartner AKEOneFlows AKEOnlineTickets
open AKEClockDomains

theorem solution (g : Config) (T n : ℕ) (cover : One g T n)
    (avk ask qsk psk nonce : W) (p q : Public) (cp cq : Cert)
    (np : p.id.length≤T) (nq : q.id.length≤T) (nn : nonce.length=n)
    (ep : p.ek.length≤max T (g.E.machine PKE.Alg.keyGen).time)
    (eq : q.ek.length≤max T (g.E.machine PKE.Alg.keyGen).time)
    (vp : p.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time)
    (vq : q.vk.length≤max T (g.S.machine Signature.Alg.keyGen).time)
    (ha : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (ks : (q.vk,qsk)∈(Signature.keyGen g.s g.S).support)
    (ke : (p.ek,psk)∈(PKE.keyGen g.e g.E).support)
    (ip : cp∈(issue g ask p).support) (iq : cq∈(issue g ask q).support) :
    ∀ out∈(respond g avk qsk nonce cq cp).support, ∃ r k, out=some (r,p.id,k) ∧
      accept g avk psk nonce p.id r=PMF.pure (some (q.id,k)) := by
  exact AKEClockDomains.authenticated_delivery g T n cover avk ask qsk psk nonce p q cp cq np nq nn ep eq vp vq ha hs he ka ks ke ip iq
