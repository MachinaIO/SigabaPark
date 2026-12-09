import Definitions.Def_Foundations_AKEIncomingCertificates

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains
open AKEIncomingCertificates

theorem Foundations.AKE.incoming_ca_submission_domain (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (q : Fin 7 × W) (s : State) (c : Cert) (hw : q.2.length≤A.time) (hit : incoming q s=some c) :
    Signature.IsMsg g.a (payload c.owner) := by
  sorry
