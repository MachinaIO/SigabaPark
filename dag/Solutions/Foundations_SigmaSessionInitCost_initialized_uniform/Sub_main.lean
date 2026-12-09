import Definitions.Def_Foundations_SigmaSessionInitCost

open Foundations Foundations.SigmaSessionInitCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM SigmaSessionInitTape
open SigmaShares SigmaReplayClosedQueue MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot

theorem solution :
∃ K e : ℕ,∀ p : Params,(pipeline p).cost≤K*(SigmaReplayClosedQueue.size p+1)^e := by
  exact Foundations.SigmaSessionInitCost.pipeline_uniform
