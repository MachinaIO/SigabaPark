import Definitions.Def_Foundations_AKECertRelayBounds

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open AKEPartner AKEOneFlows AKECAOracle AKECertJournalPort AKECertSigningRelay
open AKECertRelayBounds

theorem Foundations.AKE.ca_native_registration_resources {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :
    (routine op Q L B).time ≤ RejectionForward.work (RejectionForward.prepCount Q L) (cap Q L B) +
      queryTime Q L + RejectionForward.work (finishCount Q L) (cap Q L B) ∧
    Fintype.card (routine op Q L B).State ≤ 60*(RejectionForward.prepCount Q L+finishCount Q L)+12 := by
  exact AKECertRelayBounds.resources op Q L B
