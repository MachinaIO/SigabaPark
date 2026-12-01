import Definitions.Def_Foundations_AKECompletionOrigin

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEClockDomains AKECertificateStop AKERegistryOrigin AKERegistryGame
open AKECompletionOrigin

theorem solution (g : Config) (n : ℕ) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (b : Base) (prior : Sound b.1) (q : Fin 7 × W) (width : q.2.length≤A.time) (r : Event × State)
    (fr : Finish) (hr : r∈(step g n q b.1.1).support) (done_ : r.1.finished=some fr)
    (user : User) (registered : user∈b.1.1.users) (identified : user.cert.owner.id=fr.peer)
    (clean : detect g b.1.1.authority.1 q b=none) :
    ∃ c, incoming q b.1.1=some c ∧ c.owner=user.cert.owner := by
  exact AKECompletionOrigin.owner g n A cover b prior q width r fr hr done_ user registered identified clean
