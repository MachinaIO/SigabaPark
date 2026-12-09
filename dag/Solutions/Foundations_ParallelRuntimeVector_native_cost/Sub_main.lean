import Definitions.Def_Foundations_ParallelRuntimeVector

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open ParallelRuntimeQuery (W state)
open ParallelRuntimeBatch (rounds batch step Space)
open Foundations.ParallelRuntimeVector

theorem solution (d n j : ℕ) (A : Machine 1) :
    let H := port A.time d n j
    (machine d n j A).cost ≤ InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (j*n) 0*
      InlineFwd.wsFactor 0*A.cost := by
  exact Foundations.ParallelRuntimeVector.budget d n j A
