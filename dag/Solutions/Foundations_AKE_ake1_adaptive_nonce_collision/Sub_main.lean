import Definitions.Def_Foundations_AKEOneNonce

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions
open AKEOneNonce

theorem solution (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : State) :
    let m : Monitor := {base:=(s,[])}
    (A.runWith (handler g n pf ideal) input m).toOuterMeasure {r | r.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^n) := by
  exact AKEOneNonce.nonce_bound g n pf ideal A input s
