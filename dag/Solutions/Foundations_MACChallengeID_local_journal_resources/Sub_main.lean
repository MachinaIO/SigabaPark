import Definitions.Def_Foundations_MACChallengeIDLocalJournalCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W)
open MACChallengeIDLocalJournalTape
open VerificationDenyTape (history pair)
open MultiTapeTM (frame)
open MACChallengeIDLocalJournalCost

theorem solution (ops : ℕ) (ins : Bool) (B R T : ℕ) :
    (routine ops ins B R T).time≤RejectionForward.work (count B R T) B ∧
    Fintype.card (routine ops ins B R T).State≤60*count B R T := by
  exact MACChallengeIDLocalJournalCost.resources ops ins B R T
