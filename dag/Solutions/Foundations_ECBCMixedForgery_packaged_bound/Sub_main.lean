import Definitions.Def_Foundations_ECBCMixedForgery

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashComposeMachineSwitch (win)
open PRFMAC
open ECBCMixedPackage (raw)
open ECBCMixedRouter (checker)
open scoped ENNReal
open Foundations.ECBCMixedForgery

theorem solution (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (f g : W → Block c.blockLen → Block c.blockLen)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (f k) x)))
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) (δ η : ℝ) (hd₁ : 0≤δ) (he₁ : 0≤η)
    (space : (L+1)*(checker (parameters bits L c) (c.blockLen*L) w A).time<2^c.blockLen)
    (hF : ECBCTwoRates.advantage ((L+2)*(checker (parameters bits L c) (c.blockLen*L) w A).time) ((uniformWord c.keyLen).map f) δ)
    (hG : ECBCTwoRates.advantage (checker (parameters bits L c) (c.blockLen*L) w A).time ((uniformWord c.keyLen).map g) η) :
    let pm := parameters bits L c
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (ECBCCallerMachine.machine p c L w G E)
      (ECBCCallerPackage.det p c L w G E hd ed)
    let B := checker pm (c.blockLen*L) w A
    let Q := B.time
    B.cost≤TRelay.tFactor (ECBCMixedRouter.router (c.blockLen*L) w) (MAC.paramsWord pm).length*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        η+(δ+(Q:ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^c.blockLen)+(Q.choose 2:ℝ)/2^c.blockLen)+(1/2)^w := by
  exact Foundations.ECBCMixedForgery.bound bits L w p c G E hd ed hn hw f g inner outer A δ η hd₁ he₁ space hF hG
