import Definitions.Def_Foundations_AKECAAdaptivePorts

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKECAOracle AKECertificateStop
open AKECAProgram AKECAOracleClient
open AKECAAdaptivePorts

theorem solution (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W)
    (B : Machine 2) (realizes : Realizes g B (program g n pf ideal A params))
    (secure : Signature.Secure g.a g.CA) :
    (2:ℝ)^g.a.secBits * prob (AKECAExtraction.observed g n pf ideal A params) (fun r => bad r.2)
      ≤ AKENativeCA.budget g B := by
  exact AKECAAdaptivePorts.charge g n pf ideal A params B realizes secure
