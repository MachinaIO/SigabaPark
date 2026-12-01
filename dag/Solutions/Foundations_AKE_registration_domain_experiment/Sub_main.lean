import Definitions.Def_Foundations_AKERegistrationGame

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains
open AKERegistrationGame

theorem solution (g : Config) (n : ℕ) (A : Machine 7) (pf : Partner)
    (cover : Covers g.a.msgLens (certBound g A.time)) (ideal : Bool) (params : W) :
    experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params=
      experiment (guarded g n) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKERegistrationGame.experiment_eq g n A pf cover ideal params
