import Definitions.Def_Foundations_NoncePadTestRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open NoncePadTestPacket (before request compare)
open Foundations.NoncePadTestRelay

theorem solution {σ : Type} (A : Machine 1) (L : ℕ) (tag : Fin 1 × W → StateT σ PMF W)
    (ht : ∀ q s,∀ z∈(tag (0,q) s).support,z.1.length≤L) (m t v : W) (s : σ)
    (hq : (encodeTuple [m,t,v]).length≤A.time) :
    oracle A L tag (0,encodeTuple [m,t,v]) s = (tag (0,v++m) s).map fun z => ([decide (z.1=t)],z.2) := by
  exact Foundations.NoncePadTestRelay.canonical A L tag ht m t v s hq
