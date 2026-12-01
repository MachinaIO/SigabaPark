import Definitions.Def_Foundations_ParallelRuntimeBatch

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open ParallelRuntimeQuery (W state prepare save data cap pins routine)
open Foundations.ParallelRuntimeBatch

theorem solution (C d n j : ℕ) : SRuns (batch C d n j).machine (batch C d n j).time (Space C n j) (rounds d n j) := by
  exact Foundations.ParallelRuntimeBatch.scan C d n j
