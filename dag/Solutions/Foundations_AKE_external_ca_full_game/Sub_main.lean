import Definitions.Def_Foundations_AKECAInteraction

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKECAOracle AKECAPublicSteps
open AKECAInteraction

theorem solution (g : Config) (n : ℕ) (pf : Partner) (A : Machine 7)
    (cover : Covers g.a.msgLens (certBound g A.time)) (params : W) (ideal : Bool) :
    (Signature.keyGen g.a g.CA).bind (fun keys =>
      experiment (external g n keys.1 (Signature.signOracle g.a g.CA none keys.2)) pf
        (uniformWord g.keyLen) static ideal A params)=
      experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKECAInteraction.experiment_eq g n pf A cover params ideal
