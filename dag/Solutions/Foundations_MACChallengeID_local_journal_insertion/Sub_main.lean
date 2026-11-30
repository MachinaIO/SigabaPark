import Definitions.Def_Foundations_MACChallengeIDJournalPorts

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer)
open MACChallengeIDLocalJournalTape
open MACChallengeIDLocalJournalCost (routine shape)
open VerificationDenyTape (history pair)
open MACChallengeIDJournalPorts

theorem solution {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (B R T : ℕ) (base : W)
    (xs : Log) (z : W × W) (hin : (packet base xs).length≤B) (hout : (packet base (xs++[z])).length≤B) :
    Relay.FwdRuns O (routine ops true B R T) (outer (pair z) [] (packet base xs))
      (fun u => PMF.pure (outer (pair z) [] (packet base (xs++[z])),u)) := by
  exact MACChallengeIDJournalPorts.insert O B R T base xs z hin hout
