import Definitions.Def_Foundations_SigChallengeIDSignatureJournalGame

open Foundations
open SigabaNeo Cslib SigChallengeIDActiveCalls
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference erase)
open SigChallengeIDFinishPrimitive (Saved terminal)
open SigChallengeIDRespondPrimitive (History record eligible response)
open SigChallengeIDSignatureJournalGame

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (A : Machine ID.Attack.active.channels.length) :
    (ID.exp p (signature p q J n) ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      (forgery p q J n A).toOuterMeasure {o | Signature.Wins q o} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  exact SigChallengeIDSignatureJournalGame.security p q J n hn A
