import Definitions.Def_Foundations_MACChallengeIDReachableStorage

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference)
open SigChallengeIDSessionClock (growth)
open MACChallengeIDSessionJournal (atk)
open VerificationDenyTape (history)
open MACChallengeIDReachableStorage

theorem solution (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    let O := fun r : Fin atk.channels.length × W => reference atk n (MAC.sign q J k) dec (atk.channels.get r.1,r.2)
    ∀ y∈(A.runWith O input (({} : ID.GameState),none,[])).support,
      (history y.2.2.2.reverse).length≤A.time*(4*(n+(J.machine MAC.Alg.sign).time)+5) := by
  exact MACChallengeIDReachableStorage.reachable q J n k dec A input
