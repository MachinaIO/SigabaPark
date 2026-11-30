import Definitions.Def_Foundations_GuardedPrefixSession

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing EncodedPRF GuardedPrefixTape
open GuardedPrefixHistory (history bit bad)
open MaskedLastPrefix (related)
open Foundations.GuardedPrefixSession

theorem solution {B : ℕ} {Y : Type} (e : Relay.WordLe B → W) (width : ∀ x,(e x).length≤B)
    (g : W → Y) (b : Bool) (Q : ℕ) (a : Tree (Relay.WordLe B) Y) (s : List (Relay.WordLe B))
    (limit : s.length+(transcript (g ∘ e) a).2.length≤Q) :
    session e g b Q a (history (pairs e s)) =
      PMF.pure (transcript g (RandomPrefixGuard.guardQuery related e b s a)) := by
  exact Foundations.GuardedPrefixSession.exact_game e width g b Q a s limit
