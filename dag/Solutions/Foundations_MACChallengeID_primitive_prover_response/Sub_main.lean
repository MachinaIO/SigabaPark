import Definitions.Def_Foundations_SigChallengeIDRespondPrimitive

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive

theorem solution
    (q : MAC.Params) (J : Impl MAC.sig) (k : W) (n : ℕ) (hn : n∈q.msgLens)
    (req : W) (s : ID.GameState) (log : History) (won : Bool) (dec : W → W → PMF W) :
    ProbOracleComp.runWith (MAC.vqOracle q J k) (SigChallengeIDRespondPrimitive.response MAC.signOp ID.Attack.weakActive n req s) (log,won) =
      (SigChallengeIDSession.handler ID.Attack.weakActive n (MAC.sign q J k) dec (2,req) s).map (fun x =>
        (x,(record log (eligible ID.Attack.weakActive n req s) x.1,won))) := by
  exact SigChallengeIDRespondPrimitive.mac q J k n hn req s log won dec
