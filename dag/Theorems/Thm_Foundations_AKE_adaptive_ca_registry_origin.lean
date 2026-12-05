import Definitions.Def_Foundations_AKERegistryGame

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKERegistryOrigin AKECAExtraction
open AKERegistryGame

theorem Foundations.AKE.adaptive_ca_registry_origin (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal stopped : Bool)
    (A : Machine 7) (input : W) (r : W × Monitor)
    (hr : r∈(A.runWith (handler g n pk (Signature.signOracle g.a g.CA none ask) pf ideal stopped)
      input (start pk,none)).support) : Sound r.2.1.1 := by
  sorry
