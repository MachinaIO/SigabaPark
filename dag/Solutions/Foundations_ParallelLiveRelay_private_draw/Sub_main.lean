import Definitions.Def_Foundations_ParallelLiveRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing ElGamalM EtMR MRoutine
open ParallelLivePacket (W)
open Foundations.ParallelLiveRelay

theorem solution {σ : Type} (M : Machine) (t H : ℕ) (A : Machine 1) (x : W) (e : W → W)
    (eval : ∀ u : W,u.length≤cap t (Fetch.fetch A).time → M.run u=PMF.pure (e u))
    (O : Fin 1 × W → StateT σ PMF W) (width : ∀ q s,∀ z∈(O (0,q) s).support,z.1.length≤H)
    (input : W) (s : σ) :
    (machine M t H A x).runWith O input s=(uniformWord t).bind fun k => A.runWith (tag O e k) x s := by
  exact Foundations.ParallelLiveRelay.run M t H A x e eval O width input s
