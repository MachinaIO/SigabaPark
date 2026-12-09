import Definitions.Def_Foundations_CMACGeneralReduction

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open Foundations.CMACGeneralReduction

theorem solution {n T : ℕ} (hn : 0<n) (r : W) (w : ℕ) (a : Tree (Relay.WordLe T) W) (g : Block n → Block n) :
    let h := fun q : Relay.WordLe T => CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val w
    let t := transcript g (reduction hn r w a)
    let u := transcript h a
    t.1=u.1 ∧ t.2.length≤1+(T/n+1)*u.2.length := by
  exact Foundations.CMACGeneralReduction.law hn r w a g
