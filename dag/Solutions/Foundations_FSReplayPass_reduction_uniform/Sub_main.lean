import Definitions.Def_Foundations_FSReplayPass

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open Foundations.FSReplayPass

theorem solution (p : SigmaProtocol.Params) (ps : Signature.Params) (cap : ℕ) {R : Relation} (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (d : Challenge p) (A : Machine 2) (x bits : Word) (ss : List (Sample p)) (cs : List (Challenge p)) :
    pass p ps cap I y d A x bits ss cs=PMF.pure (runWithAnswers d
      (program (signer ps p) (check ps p I y) (client p cap A x bits) ss) cs) := by
  apply FSReplayPass.correct <;> assumption
