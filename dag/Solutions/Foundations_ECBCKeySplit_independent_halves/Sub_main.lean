import Definitions.Def_Foundations_ECBCKeySplit

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion CBCFreshCollision HashComposeMachineView
open HashComposeMachineSwitch (win)
open ECBCFixedPadding (embed)
open ECBCTwoRates (table)
open Foundations.ECBCKeySplit

theorem solution (s κ m n w : ℕ) (hn : 0<n) (hw : w≤n) (f g : W → Block n → Block n) (B : Machine 1) :
    let p := PRFMAC.prfParams s (2*κ) m w
    let F := (uniformWord κ).map f
    let G := (uniformWord κ).map g
    let H := BlockMACForgery.family (2*κ) (fun k => ECBCCallerMachine.tag n hn w
      (CBCFixedInputs.raw (f (k.take κ))) (CBCFixedInputs.raw (g (k.drop κ))))
    outputsOne (PRF.prfExp p H B) =
      win (CBCFixedView.codec m w) B (PRF.paramsWord p) (table hw (embed hn) F G) := by
  exact Foundations.ECBCKeySplit.split s κ m n w hn hw f g B
