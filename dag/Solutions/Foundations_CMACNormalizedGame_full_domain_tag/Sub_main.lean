import Definitions.Def_Foundations_CMACNormalizedGame

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
open HashComposeMachineView (W)
open Foundations.CMACNormalizedGame

theorem solution {n T : ℕ} (hn : 0<n) (r : W) (g : Block n → Block n) (q : Relay.WordLe T) :
    CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n =
      PRF.funWord (cbcMacFinite g (code hn r (cbcMacFinite g (seed n (T/n))) q)) := by
  exact Foundations.CMACNormalizedGame.actual hn r g q
