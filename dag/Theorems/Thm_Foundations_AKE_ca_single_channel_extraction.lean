import Definitions.Def_Foundations_AKECAExtraction

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram AKEClockDomains
open AKECAExtraction

theorem Foundations.AKE.ca_single_channel_extraction (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W) :
    (observed g n pf ideal A params).toOuterMeasure {r | bad r.2}=
      (forgery g (reduction g n pf ideal A params)).toOuterMeasure {o | Signature.Wins g.a o} := by
  sorry
