import Definitions.Def_Foundations_SigChallengeIDRespondPrimitive

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive

theorem solution
    (q : Signature.Params) (J : Impl Signature.sig) (sk : W) (n : ℕ) (hn : n∈q.msgLens)
    (req : W) (s : ID.GameState) (log : History) (dec : W → W → PMF W) :
    ProbOracleComp.runWith (Signature.signOracle q J none sk) (SigChallengeIDRespondPrimitive.response 0 ID.Attack.active n req s) log =
      (SigChallengeIDSession.handler ID.Attack.active n (Signature.sign q J sk) dec (2,req) s).map (fun x =>
        (x,record log (eligible ID.Attack.active n req s) x.1)) := by
  exact SigChallengeIDRespondPrimitive.signature q J sk n hn req s log dec
