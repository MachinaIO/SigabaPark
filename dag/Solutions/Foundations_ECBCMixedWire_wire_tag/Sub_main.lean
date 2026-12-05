import Definitions.Def_Foundations_ECBCMixedWire

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView
open Foundations.ECBCMixedWire

theorem solution {n L : ℕ} (hn : 0<n) (w : ℕ) (hw : w≤n) (f g : Block n → Block n) (q : Relay.WordLe (n*L)) :
    ECBCCallerMachine.tag n hn w (CBCFixedInputs.raw f) (CBCFixedInputs.raw g) q.val =
      PRF.funWord (TruncatedCBC.first hw (g (tag f (embed hn q)))) := by
  exact Foundations.ECBCMixedWire.word hn w hw f g q
