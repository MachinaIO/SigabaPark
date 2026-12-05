import Definitions.Def_Foundations_SigChallengeIDResponseCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDResponsePacket (start finish load widthP wire)
open SigChallengeIDResponsePort (bound port)
open SigChallengeIDResponseCost

theorem solution {ops : ℕ} (op : Fin ops) (n L B : ℕ) :
    let C := SigChallengeIDResponseCost.count n L B
    let V := bound n L B
    (port op n L B).time≤RejectionForward.work C V+
      (max (queryTime n L) (RejectionForward.work 1 V)+1)+RejectionForward.work 5 V ∧
    Fintype.card (port op n L B).State≤60*(C+6)+13 := by
  exact SigChallengeIDResponseCost.resources op n L B
