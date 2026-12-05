import Definitions.Def_Foundations_ParallelRuntimeVector

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open ParallelRuntimeQuery (W state)
open ParallelRuntimeBatch (rounds batch step Space)
open Foundations.ParallelRuntimeVector

theorem solution (d n j : ℕ) (A : Machine 1) (g : W → W) (x : W) :
    (machine d n j A).runWith (host g) x ()=A.runWith (host (bytes d n g j)) x () := by
  exact Foundations.ParallelRuntimeVector.law d n j A g x
