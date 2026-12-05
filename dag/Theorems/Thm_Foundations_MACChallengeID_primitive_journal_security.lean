import Definitions.Def_Foundations_MACChallengeIDSessionJournal

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference)
open SigChallengeIDRespondPrimitive (History response eligible record)
open SigChallengeIDFinishPrimitive (entry done)
open MACChallengeIDSessionJournal

theorem Foundations.MACChallengeID.primitive_journal_security
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine atk.channels.length) :
    (ID.exp p (SigChallengeIDActiveCalls.mac p q J n) atk A).toOuterMeasure {x | x.2.won=true} ≤
      ((uniformWord q.keyLen).bind (separateRun p q J n A)).toOuterMeasure {b | b=true} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  sorry
