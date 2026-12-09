import Definitions.Def_Foundations_AKECertNativeSource

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open AKEPartner AKEOneSessions AKEOneFlows AKECAOracle AKECertJournalPort AKECertRelayBounds
open AKECertNativeSource

theorem Foundations.AKE.ca_native_certificate_program (g : Config) (pk sk : W) (Q L T : ℕ) (u : Public) (j : Journal)
    (width : (payload u).length≤Q) (timeEq : L=(g.CA.machine Signature.Alg.sign).time)
    (count : j.length≤T) (bounds : ∀ r∈j,r.1.length≤Q ∧ r.2.length≤L)
    (domain : Signature.IsMsg g.a (payload u)) :
    Relay.FwdRuns (AKENativeCA.ports g pk sk)
      (AKECertSigningRelay.routine 0 Q L (T*rowSpace Q L))
      (Inline.layout (m:=3) (payload u) [] (journal j))
      (fun remote => (ProbOracleComp.runWith (AKENativeCA.ports g pk sk)
        (AKECAAdaptivePorts.signOnly (AKECAProgram.certify g u j)) remote).map (layout u)) := by
  exact AKECertNativeSource.compile g pk sk Q L T u j width timeEq count bounds domain
