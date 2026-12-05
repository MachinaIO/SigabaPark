import Definitions.Def_Foundations_GuardedSilentGame

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib EncodedPRF
open GuardedPrefixHost (State enc next room packet)
open GuardedPrefixHistory (bit history)
open GuardedStateRelay (W)
open Foundations.GuardedSilentGame

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B N C S : ℕ) (E : Machine)
    (q x : W) (s : State) (he : E.run q=PMF.pure x) (hq : q.length≤C) (hs : q.length≤S)
    (hx : x.length≤C) (hl : (history (s.getD [])).length≤C)
    (hn : (s.getD []).length≤N) (width : ∀ z ∈ s.getD [],z.1.length<B ∧ z.2.length<B)
    (out : ∀ dest u,∀ z ∈ (O (0,dest) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port B N C S E) (Inline.layout q [] (enc s)) (fun u =>
      if s.isNone || bit q x (s.getD []) then PMF.pure (Inline.layout q [] [],u)
      else (O (0,x) u).map fun z => (Inline.layout q z.1 (enc (some ((q,x)::s.getD []))),z.2)) := by
  exact Foundations.GuardedSilentGame.step O B N C S E q x s he hq hs hx hl hn width out
