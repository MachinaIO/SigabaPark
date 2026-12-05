import Definitions.Def_Foundations_SigChallengeIDVerifierRetirePort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row row journal)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDVerifierRetire
open SigChallengeIDVerifierRetirePort

theorem solution
    (ops n B : ℕ) :
    let count := (B+2)*(12*n+20*B+80)
    (port ops n B).time≤RejectionForward.work count B ∧ Fintype.card (port ops n B).State≤60*count := by
  exact SigChallengeIDVerifierRetirePort.cost ops n B
