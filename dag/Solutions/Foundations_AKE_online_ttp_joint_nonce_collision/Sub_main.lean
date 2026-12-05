import Definitions.Def_Foundations_AKEOnlineNonce

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineNonce

theorem solution (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : Store) :
    (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).toOuterMeasure {r | r.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^n) := by
  exact AKEOnlineNonce.collision g n pf ideal A input s
