import Definitions.Def_Foundations_SigChallengeIDVerifierRetirePort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row row journal)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDVerifierRetire
open SigChallengeIDVerifierRetirePort

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (n B : ℕ)
    (idx : W) (xs : List Row) (h : good n xs) (hi : idx.length≤B) (ht : (journal xs).length≤B) :
    Relay.FwdRuns O (port ops n B) (outer idx [] (journal xs))
      (fun u => PMF.pure (outer idx (transition xs idx).1 (journal (transition xs idx).2),u)) := by
  exact SigChallengeIDVerifierRetirePort.forwards O n B idx xs h hi ht
