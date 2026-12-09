import Definitions.Def_Foundations_ECBCPrimitiveForgery

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed EncodedPRF PrefixCBCExpansion HashComposeMachineView
open ECBCTwoRates (advantage table)
open Foundations.ECBCPrimitiveForgery

theorem solution (bits L m w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hm : m≤c.blockLen*L)
    (hw : w≤c.blockLen) (f g : W → Block c.blockLen → Block c.blockLen)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (f k) x)))
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) (δ η : ℝ) (hδ : 0≤δ) (hη : 0≤η)
    (space : (m/c.blockLen+1)*(machB bits (2*c.keyLen) m w A).time<2^c.blockLen)
    (F : advantage ((m/c.blockLen+2)*(machB bits (2*c.keyLen) m w A).time) ((uniformWord c.keyLen).map f) δ)
    (H : advantage (machB bits (2*c.keyLen) m w A).time ((uniformWord c.keyLen).map g) η) :
    let pm := params bits (2*c.keyLen) m
    let B := machB bits (2*c.keyLen) m w A
    let Q := B.time
    let d := m/c.blockLen+1
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (ECBCCallerMachine.machine p c L w G E)
      (ECBCCallerPackage.det p c L w G E hd ed)
    MAC.Correct pm I ∧ B.cost≤redFactor bits (2*c.keyLen) m w*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        η+(δ+(Q:ℝ)^2*((d+1:ℕ):ℝ)^2/(2*2^c.blockLen)+(Q.choose 2:ℝ)/2^c.blockLen)+(1/2)^w := by
  exact Foundations.ECBCPrimitiveForgery.bound bits L m w p c G E hd ed hn hm hw f g inner outer A δ η hδ hη space F H
