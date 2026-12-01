import Definitions.Def_Foundations_GuardedPrefixHost

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing
open GuardedStateRelay (W)
open GuardedPrefixHistory (history bit)
open GuardedPacketFrames (log)
open Foundations.GuardedPrefixHost

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B N C S : ℕ) (E : Machine)
    (dummy q x : W) (s : State) (he : E.run q=PMF.pure x) (hq : q.length≤C) (hs : q.length≤S)
    (hx : x.length≤C) (hd : dummy.length≤C) (hl : (history (s.getD [])).length≤C)
    (hn : (s.getD []).length≤N) (width : ∀ z ∈ s.getD [],z.1.length<B ∧ z.2.length<B)
    (out : ∀ u,∀ z ∈ (O (0,(next dummy q x s).1) u).support,z.1.length≤S) :
    Relay.FwdRuns O (GuardedStateRelay.port (packet B N C S E dummy) S (room C+1) C) (Inline.layout q [] (enc s))
      (fun u => (O (0,(next dummy q x s).1) u).map fun z => (Inline.layout q z.1 (enc (next dummy q x s).2),z.2)) := by
  exact Foundations.GuardedPrefixHost.native O B N C S E dummy q x s he hq hs hx hd hl hn width out
