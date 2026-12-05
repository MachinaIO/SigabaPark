import Definitions.Def_Foundations_SigChallengeIDSignatureJournalGame

open Foundations
open SigabaNeo Cslib SigChallengeIDActiveCalls
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference erase)
open SigChallengeIDFinishPrimitive (Saved terminal)
open SigChallengeIDRespondPrimitive (History record eligible response)
open SigChallengeIDSignatureJournalGame

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (k : W × W) (hk : k ∈ (Signature.keyGen q J).support) (A : Machine ID.Attack.active.channels.length) (input : W) :
    A.runWith (fun r => host (Signature.signOracle q J none k.2) 0 n (verify p q J n k.1)
      (ID.Attack.active.channels.get r.1,r.2)) input ({},none,[]) =
      (A.runWith (SigChallengeIDSigningHistory.handler p (signature p q J n) n ID.Attack.active k.1 k.2)
        input ((({} : MACChallengeIDTrace.Trace),none),[])).map (fun y => (y.1,erase y.2)) := by
  exact SigChallengeIDSignatureJournalGame.keyed p q J n hn k hk A input
