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

theorem Foundations.MACChallengeID.native_primitive_experiment (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (A : Machine 5) :
    MAC.vqExp q J (adversary p q J n A)=(uniformWord q.keyLen).bind (separateRun p q J n A) := by
  sorry
