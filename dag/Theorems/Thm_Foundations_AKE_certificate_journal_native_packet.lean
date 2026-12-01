import Definitions.Def_Foundations_AKECertJournalPort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM
open AKEPartner AKEOneFlows AKEOneSessions AKECAOracle
open SigChallengeIDControlPorts (tapes)
open MultiTapeTM (frame)
open AKECertJournalPort

theorem Foundations.AKE.certificate_journal_native_packet {ops : ℕ} {S : Type} (O : Fin ops × W → StateT S PMF W) (B : ℕ)
    (u : Public) (tag : W) (j : Journal) (fits : (pair u tag).length≤B) (space : (journal j).length≤B) :
    Relay.FwdRuns O (SigChallengeIDControlPorts.port ops (post B) B) (tapes (pair u tag) [] (journal j))
      (fun s => PMF.pure (tapes (pair u tag) (certWord ⟨u,tag⟩) (journal (j++[(payload u,tag)])),s)) := by
  exact AKECertJournalPort.realizes O B u tag j fits space
