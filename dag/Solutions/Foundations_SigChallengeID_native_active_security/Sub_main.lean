import Definitions.Def_Foundations_SigChallengeIDNativeSecurity

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState (State session prover verifier putGame close)
open SigChallengeIDPublicGame (oracle adversary)
open SigChallengeIDNativeSemantics (marked)
open SigChallengeIDRespondPrimitive (History response slot)
open SigChallengeIDFinishPrimitive (entry terminal done)
open SigChallengeIDSignatureJournalGame (host verify outcome forgery)
open SigChallengeIDResponseJournal (Core)
open SigChallengeIDNativeSecurity

theorem solution (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (A : Machine 5) :
    (ID.exp p (SigChallengeIDActiveCalls.signature p q J n) ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      (Signature.forgeExp q J none (adversary p q J n A)).toOuterMeasure {o | Signature.Wins q o} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  exact SigChallengeIDNativeSecurity.security p q J n hn A
