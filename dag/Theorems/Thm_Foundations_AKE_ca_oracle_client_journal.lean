import Definitions.Def_Foundations_AKECAOracleClient

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram
open AKECAOracleClient

theorem Foundations.AKE.ca_oracle_client_journal (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (client g n pk pf ideal A input s) s.1.2 =
      (A.runWith (handler g n pk O pf ideal true) input (s,none)).map (fun r => AKECATerminal.submission r.2) := by
  sorry
