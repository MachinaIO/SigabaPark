import Definitions.Def_Foundations_AKECertRelayBounds

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open AKEPartner AKEOneFlows AKECAOracle AKECertJournalPort AKECertSigningRelay
open AKECertRelayBounds

theorem Foundations.AKE.ca_registration_history_space (Q L : ℕ) (j : Journal)
    (bounded : ∀ r∈j,r.1.length≤Q ∧ r.2.length≤L) :
    (journal j).length ≤ j.length*rowSpace Q L := by
  exact AKECertRelayBounds.journal_space Q L j bounded
