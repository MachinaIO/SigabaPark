import Definitions.Def_Foundations_ECBCFixedPadding

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView
open Foundations.ECBCFixedPadding

theorem solution {n m : ℕ} (hn : 0<n) (w : ℕ) (hw : w≤n) (f g : Block n → Block n) (q : Block m) :
    ECBCCallerMachine.tag n hn w (CBCFixedInputs.raw f) (CBCFixedInputs.raw g) (PRF.funWord q) =
      PRF.funWord (TruncatedCBC.first hw (g (tag f (embed hn q)))) := by
  exact Foundations.ECBCFixedPadding.word hn w hw f g q
