import Definitions.Def_Foundations_MACChallengeIDSessionJournal

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference)
open SigChallengeIDRespondPrimitive (History response eligible record)
open SigChallengeIDFinishPrimitive (entry done)
open MACChallengeIDSessionJournal

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (A : Machine atk.channels.length) (input : W) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    (A.runWith (fun r => host p q.keyLen B n (MAC.vqOracle q J k) (atk.channels.get r.1,r.2))
      input ((({} : ID.GameState),none,[]),false)).map (fun y => (y.1,y.2.1)) =
      (A.runWith (SigChallengeIDSigningHistory.handler p (SigChallengeIDActiveCalls.mac p q J n) n atk k k)
        input ((({} : MACChallengeIDTrace.Trace),none),[])).map (fun y => (y.1,SigChallengeIDResponseJournal.erase y.2)) := by
  exact MACChallengeIDSessionJournal.keyed p q J corr n hn k hk A input
