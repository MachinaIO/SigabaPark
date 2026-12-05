import Definitions.Def_Foundations_GuardedFallbackReduction

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open GuardedStateRelay (W)
open GuardedFallbackMachine (serve finish joint)
open Foundations.GuardedFallbackReduction

theorem solution {σ : Type} (E : Machine) (H : ℕ) (b : Bool) (A : Machine 1) (pw : W) (e : W → W)
    (eval : ∀ q : W,q.length≤(driver A pw).time → E.run q=PMF.pure (e q))
    (O : Fin 1 × W → StateT σ PMF W) (out : ∀ q s,∀ z∈(O (0,q) s).support,z.1.length≤H) (u : σ) :
    (reduction E H b A pw).runWith O [] u =
      (A.runWith (serve O e) pw (some [],u)).map (fun z =>
        ([if z.2.1.isNone then b else MAC.Accepts z.1],z.2.2)) := by
  exact Foundations.GuardedFallbackReduction.game E H b A pw e eval O out u
