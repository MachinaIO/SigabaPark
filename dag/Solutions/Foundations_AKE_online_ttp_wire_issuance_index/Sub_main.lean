import Definitions.Def_Foundations_AKEOnlinePublicIssuer

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlinePublicIssuer

theorem solution (g : Scheme) (n : ℕ) (s : Store) (rows : List W) (p q rP rQ : W) (u v : Keys)
    (prior : s.log=encodeTuple rows) (lp : rP.length=n) (lq : rQ.length=n)
    (kp : s.registry.lookup p=some u) (kq : s.registry.lookup q=some v) :
    ∀ z∈(dispatchTTP g n (request p q rP rQ) s).support, ∃ tq tp,
      z.1.output=pairWord tq tp q rQ ∧
      (view z.2.log).entries.lookup (lookupKey q p rP rQ tq)=some (view s.log).count ∧
      (view z.2.log).entries.lookup (lookupKey p q rP rQ tp)=some (view s.log).count := by
  exact AKEOnlinePublicIssuer.dispatch_origin g n s rows p q rP rQ u v prior lp lq kp kq
