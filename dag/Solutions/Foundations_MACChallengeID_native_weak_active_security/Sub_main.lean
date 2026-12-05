import Definitions.Def_Foundations_MACChallengeIDNativeSecurity

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState (State session prover verifier putGame close)
open MACChallengeIDNativeGame (oracle adversary bound)
open SigChallengeIDNativeSemantics (marked)
open SigChallengeIDRespondPrimitive (response slot record eligible)
open SigChallengeIDFinishPrimitive (entry done)
open SigChallengeIDResponseJournal (Core)
open VerificationReplay (Signed)
open MACChallengeIDSessionJournal (atk separate separateRun)
open MACChallengeIDNativeSecurity

theorem solution (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine 5) :
    (ID.exp p (SigChallengeIDActiveCalls.mac p q J n) atk A).toOuterMeasure {x | x.2.won=true} ≤
      (MAC.vqExp q J (adversary p q J n A)).toOuterMeasure {b | b=true}+
        (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  exact MACChallengeIDNativeSecurity.security p q J corr n hn A
