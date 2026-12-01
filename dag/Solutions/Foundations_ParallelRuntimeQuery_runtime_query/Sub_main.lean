import Definitions.Def_Foundations_ParallelRuntimeQuery

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open Foundations.ParallelRuntimeQuery

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (C d n : ℕ) (q a rem : W)
    (hq : q.length≤C) (ha : a.length≤C) (hr : rem.length≤C) :
    Relay.FwdRuns O (routine C d n) (state q a rem) (fun u => (O (0,rem.take d) u).map fun z =>
      (state q (if rem=[] then a else a++z.1.take n) (rem.drop d),z.2)) := by
  exact Foundations.ParallelRuntimeQuery.native O C d n q a rem hq ha hr
