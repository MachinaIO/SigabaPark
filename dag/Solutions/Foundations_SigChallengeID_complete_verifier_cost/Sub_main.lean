import Definitions.Def_Foundations_SigChallengeIDFinishCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDFinishPacket (load wire endP)
open SigChallengeIDPacketRetirement (dispatch lo)
open SigChallengeIDFinishCost

theorem solution {ops : ℕ} (op : Fin ops) (n B : ℕ) :
    let M := SigChallengeIDFinishCost.limit n B
    let V := budget n B
    let C := SigChallengeIDDispatchCost.count n B+12*M+30
    let D := 80*(M+2)
    (port op n B).time ≤ RejectionForward.work C V+
        (max (queryTime M 2) (RejectionForward.work 1 V)+1)+RejectionForward.work D V ∧
    Fintype.card (port op n B).State ≤ 60*(C+D+1)+13 := by
  exact SigChallengeIDFinishCost.resources op n B
