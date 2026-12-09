import Definitions.Def_Foundations_ParallelReplyRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM MRoutine ElGamalM EtMR NonceRouteWorkspace
open ThresholdGSFlatRelay (W headM tailM head_fit tail_fit Mc space cap procTime tail_run)
open Foundations.ParallelReplyRelay

theorem solution {τ : Type} (P : Machine) (A : Machine 1) (L : ℕ) (host : Fin 1 × W → StateT τ PMF W)
    (x : W) (s : τ) : (machine P A L).runWith host x s=A.runWith (oracle P L host) x s := by
  exact Foundations.ParallelReplyRelay.run P A L host x s
