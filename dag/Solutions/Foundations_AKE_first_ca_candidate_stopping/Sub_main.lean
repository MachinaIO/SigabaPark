import Definitions.Def_Foundations_AKECertificateStop

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKEIncomingCertificates AKEClockDomains
open AKECertificateStop

theorem solution (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    (A.runWith (handler g n pk O pf ideal false) input (s,none)).toOuterMeasure {r | bad r.2}=
    (A.runWith (handler g n pk O pf ideal true) input (s,none)).toOuterMeasure {r | bad r.2} := by
  exact AKECertificateStop.stopping g n pk O pf ideal A input s
