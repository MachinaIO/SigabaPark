import Definitions.Def_Foundations_SigChallengeIDVerifierRetirePort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row row journal)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDVerifierRetire
open SigChallengeIDVerifierRetirePort

theorem Foundations.SigChallengeID.verifier_retirement_program_size
    (n B : ℕ) : (program n B).pcount≤(B+2)*(12*n+20*B+80) := by
  sorry
