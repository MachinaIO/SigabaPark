import Definitions.Def_Foundations_GuardedPrefixEncodedGame

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing EncodedPRF GuardedPrefixTape
open GuardedPrefixHistory (history bit bad)
open MaskedLastPrefix (related)
open GuardedPrefixSession (pairs cap logsize)
open Foundations.GuardedPrefixEncodedGame

theorem solution {B : ℕ} {Y : Type} (e : Relay.WordLe B → W) (width : ∀ x,(e x).length≤B)
    (E : Machine) (enc : ∀ q : Relay.WordLe B,E.run q.val=PMF.pure (e q))
    (g : W → Y) (b : Bool) (Q : ℕ) (a : Tree (Relay.WordLe B) Y) (s : List (Relay.WordLe B))
    (limit : s.length+(transcript (g ∘ e) a).2.length≤Q) :
    session (B:=B) E g b Q a (history (pairs e s)) =
      PMF.pure (transcript g (RandomPrefixGuard.guardQuery related e b s a)) := by
  exact Foundations.GuardedPrefixEncodedGame.exact_game e width E enc g b Q a s limit
