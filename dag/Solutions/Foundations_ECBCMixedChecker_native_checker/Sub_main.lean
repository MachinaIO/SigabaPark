import Definitions.Def_Foundations_ECBCMixedChecker

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Turing TRelay PRFMAC PrefixCBCExpansion HashComposeMachineView
open ECBCMixedPackage (raw)
open ECBCMixedRouter (router sound accepts checker)
open PRFMAC.TapeRed (decodeArgs_encodeTuple decodeArgs_two)
open Foundations.ECBCMixedChecker

theorem solution {n L : ℕ} (p : MAC.Params) (valid : ∀ x, MAC.IsMsg p x ↔ x.length≤n)
    (f : Relay.WordLe n → Block L) (A : Machine 1) (input : W) :
    (checker p n L A).runWith (oracle f) input () =
      (gameWith p (fun x => PMF.pure (raw f x)) A).map (fun b => ([b],())) := by
  exact Foundations.ECBCMixedChecker.run p valid f A input
