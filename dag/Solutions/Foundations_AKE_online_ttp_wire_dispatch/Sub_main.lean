import Definitions.Def_Foundations_AKEOnlineDriver

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEWireCheck
open AKEOnlineDriver

theorem solution (g : Scheme) (n : ℕ) (s : Store) (p q rP rQ : W) (u v : Keys)
    (lp : rP.length=n) (lq : rQ.length=n) (kp : s.registry.lookup p=some u) (kq : s.registry.lookup q=some v) :
    dispatchTTP g n (request p q rP rQ) s=(distribute g p q u v rP rQ).map (fun z =>
      let w := request p q rP rQ
      let out := pairWord z.2.1 z.2.2 q rQ
      (event out,trace s (encodeTuple [unary 3,w,out]))) := by
  exact AKEOnlineDriver.ttp g n s p q rP rQ u v lp lq kp kq
