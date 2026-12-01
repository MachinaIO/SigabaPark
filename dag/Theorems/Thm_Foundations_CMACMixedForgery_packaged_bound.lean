import Definitions.Def_Foundations_CMACMixedForgery

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeMachineView Foundations.CMACMixedForgery
open Foundations.HashComposeMachineSwitch (win)
open Foundations.ECBCMixedRouter (checker)
open scoped ENNReal

theorem Foundations.CMACMixedForgery.packaged_bound (bits T w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W)
    (hr : r.length+1=c.blockLen) (G : Machine) (hd : G.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (Turing.MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) (δ : ℝ) (hd₁ : 0≤δ)
    (base : advantage (1+(T/c.blockLen+1)*(checker (CMACMixedPackage.params bits c.keyLen T) T w A).time)
      ((uniformWord c.keyLen).map g) δ) :
    let pm := CMACMixedPackage.params bits c.keyLen T
    let I := CMACCallerCorrect.system bits T p c (r++[true]) G w hd
    let B := checker pm T w A
    B.cost≤TRelay.tFactor (ECBCMixedRouter.router T w) (MAC.paramsWord pm).length*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤ δ+loss c.blockLen T B.time+(1/2)^w := by
  sorry
