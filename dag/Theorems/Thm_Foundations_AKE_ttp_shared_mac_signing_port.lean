import Definitions.Def_Foundations_AKEOnlineMACIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketJournal
open AKETicketMAC AKEClockDomains AKETicketUserHybrid
open AKEOnlineTicketForgery
open AKEOnlineMACIssuer

theorem Foundations.AKE.ttp_shared_mac_signing_port (g : Scheme) (A : Machine 7) (n : ℕ) (s : Store) (j : ℕ) (target : W) (u v : Keys)
    (P Q p q : W) (h : H) (keys : ∀ id k,s.registry.lookup id=some k → chosen A.time j s id=true → k.auth=target)
    (lu : s.registry.lookup P=some u) (rv : s.registry.lookup Q=some v)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (hp : P.length≤A.time) (hq : Q.length≤A.time)
    (np : p.length≤n) (nq : q.length≤n) :
    let left := chosen A.time j s P
    let right := chosen A.time j s Q
    distributeAt g (MAC.vqOracle g.mac g.M target) left right u v P Q p q h=
      (distribute g P Q u v p q).map (fun z =>
        (z,(h.1++signed right P p q z.2.1)++signed left Q p q z.2.2,h.2)) := by
  exact AKEOnlineMACIssuer.distribution g A n s j target u v P Q p q h keys lu rv cover hp hq np nq
