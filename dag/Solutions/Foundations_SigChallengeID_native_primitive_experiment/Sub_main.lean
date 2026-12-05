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

theorem solution (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5) :
    Signature.forgeExp q J none (adversary p q J n A)=forgery p q J n A := by
  exact SigChallengeIDNativeSecurity.experiment p q J n A
