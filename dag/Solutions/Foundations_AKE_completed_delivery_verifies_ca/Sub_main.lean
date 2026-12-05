import Definitions.Def_Foundations_AKEFinishedCertificate

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEClockDomains AKECertificateStop
open AKEFinishedCertificate

theorem solution (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (msg : W)
    (r : Event × State) (hr : r∈(deliverTo g n s i st msg).support) (done_ : r.1.finished.isSome=true) :
    ∃ c, parsed st.right msg=some c ∧ check g s.authority.1 c=PMF.pure [true] := by
  exact AKEFinishedCertificate.delivery g n s i st msg r hr done_
