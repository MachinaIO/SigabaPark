import Definitions.Def_Foundations_SigChallengeIDFinishPrimitive

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDFinishPrimitive

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (req : W) (s : ID.GameState) (sane : SigChallengeIDSessionInvariant.valid n s) (saved : Saved)
    (log : History) (stored : ∀ r ∈ log,r.2 ∈ (MAC.sign q J k r.1).support) (won : Bool) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ProbOracleComp.runWith (MAC.vqOracle q J k) (SigChallengeIDFinishPrimitive.mac p q.keyLen B log req s saved) (log,won) =
      match entry req s with
      | none => PMF.pure (([],s,saved),(log,won))
      | some v => (ID.verify2 p (SigChallengeIDActiveCalls.mac p q J n) k v.2.1 v.2.2.2).map fun out =>
        let ok := out==encBit true
        (done s saved v ok,(log,won || (decide ((v.2.1,v.2.2.2)∉log) && ok))) := by
  exact SigChallengeIDFinishPrimitive.mac_law p q J corr n hn k hk req s sane saved log stored won
