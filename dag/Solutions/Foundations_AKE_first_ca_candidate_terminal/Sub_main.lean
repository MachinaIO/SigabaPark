import Definitions.Def_Foundations_AKECATerminal

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop
open AKECATerminal

theorem solution (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    (A.runWith (handler g n pk O pf ideal false) input (s,none)).toOuterMeasure {r | bad r.2} =
      ((A.runWith (handler g n pk O pf ideal true) input (s,none)).bind
        (fun r => terminal g pk (submission r.2))).toOuterMeasure {o | Signature.Wins g.a o} := by
  exact AKECATerminal.probability g n pk O pf ideal A input s
