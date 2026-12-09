import Definitions.Def_Foundations_AKECAExtraction

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram AKEClockDomains
open AKECAExtraction

theorem solution (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W)
    (cover : Covers g.a.msgLens (certBound g A.time)) :
    (observed g n pf ideal A params).map Prod.fst=
      experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  exact AKECAExtraction.game g n pf ideal A params cover
