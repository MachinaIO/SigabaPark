import Definitions.Def_Foundations_AKECAOracleClient

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram
open AKECAOracleClient

theorem solution (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (client g n pk pf ideal A input s) s.1.2 =
      (A.runWith (handler g n pk O pf ideal true) input (s,none)).map (fun r => AKECATerminal.submission r.2) := by
  exact AKECAOracleClient.client_run g n pk ask pf ideal A input s
