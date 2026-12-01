import Definitions.Def_Foundations_GuardedSilentGame

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib EncodedPRF
open GuardedPrefixHost (State enc next room packet)
open GuardedPrefixHistory (bit history)
open GuardedStateRelay (W)
open Foundations.GuardedSilentGame

theorem solution {B : ℕ} (g : W → W) (e : Relay.WordLe B → W) (b : Bool) (a : Tree (Relay.WordLe B) W)
    (s : List (Relay.WordLe B)) :
    play g e b a (some (GuardedPrefixSession.pairs e s)) =
      transcript g (RandomPrefixGuard.guardQuery MaskedLastPrefix.related e b s a) := by
  exact Foundations.GuardedSilentGame.trace g e b a s
