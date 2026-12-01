import Definitions.Def_Foundations_GuardedFallbackMachine

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing
open GuardedPrefixHost (State enc room packet)
open GuardedPrefixHistory (history bit)
open GuardedStateRelay (W)
open Foundations.GuardedFallbackMachine

theorem solution {σ : Type} (E : Machine) (H : ℕ) (b : Bool) (A : Machine 3) (e : W → W)
    (eval : ∀ q : W,q.length≤A.time → E.run q=PMF.pure (e q))
    (O : Fin 1 × W → StateT σ PMF W) (out : ∀ q u,∀ z∈(O (0,q) u).support,z.1.length≤H)
    (x : W) (u : σ) : (machine E H b A).runWith O x u =
      (A.runWith (joint O e b) x (some [],u)).map fun z => (z.1,z.2.2) := by
  exact Foundations.GuardedFallbackMachine.run E H b A e eval O out x u
