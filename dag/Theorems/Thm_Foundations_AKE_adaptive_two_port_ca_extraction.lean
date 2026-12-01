import Definitions.Def_Foundations_AKECAAdaptivePorts

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKECAOracle AKECertificateStop
open AKECAProgram AKECAOracleClient
open AKECAAdaptivePorts

theorem Foundations.AKE.adaptive_two_port_ca_extraction (g : Config) (n : ℕ) (pk sk : W) (pf : Partner) (ideal : Bool) (A : Machine 7)
    (input : W) (s : Base) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (client g n pf ideal A input s) log=
      ProbOracleComp.runWith (Signature.signOracle g.a g.CA none sk)
        (AKECAOracleClient.client g n pk pf ideal A input s) log := by
  sorry
