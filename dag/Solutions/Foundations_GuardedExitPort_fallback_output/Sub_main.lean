import Definitions.Def_Foundations_GuardedExitPort

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open GuardedStateRelay (W)
open Foundations.GuardedExitPort

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (m : ℕ) (active b : Bool) (C : ℕ) (q log : W)
    (hq : q.length≤C) (hl : log.length≤C) : Relay.FwdRuns O (routine m active b C) (Inline.layout q [] log)
      (fun u => PMF.pure (Inline.layout q (value active b q log) log,u)) := by
  exact Foundations.GuardedExitPort.native O m active b C q log hq hl
