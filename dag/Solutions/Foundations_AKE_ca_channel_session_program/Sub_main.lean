import Definitions.Def_Foundations_AKECAProgram

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECAProgram

theorem solution {α : Type} (g : Config) (n : ℕ) (pk ask : W) (q : Fin 7 × W) (h : Host)
    (f : Event × Host → Client α) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (process g n q h >>= f) h.2=
      ((external g n pk O).step q h).bind (fun r => ProbOracleComp.runWith O (f r) r.2.2) := by
  exact AKECAProgram.process_bind g n pk ask q h f
