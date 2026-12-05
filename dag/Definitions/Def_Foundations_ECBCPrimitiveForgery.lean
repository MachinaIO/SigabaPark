import Definitions.Def_Foundations_ECBCKeySplit

/-! # Strong forgery of the actual padded and truncated two-key ECBC package
At any admitted fixed bit length, the two primitive advantages and the
collision and tag-guessing terms bound the native MAC forgery experiment. -/
set_option maxHeartbeats 1200000
namespace Foundations.ECBCPrimitiveForgery
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed EncodedPRF PrefixCBCExpansion HashComposeMachineView
open ECBCTwoRates (advantage table)

theorem bound (bits L m w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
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
  let κ := 2*c.keyLen
  let n := c.blockLen
  let b := prfParams bits κ m w
  let B := machB bits κ m w A
  have prev := ECBCCallerPackage.forgery bits L m w p c G E hd ed hn hm
    (fun k => CBCFixedInputs.raw (f k)) (fun k => CBCFixedInputs.raw (g k))
    (fun k x hk hx => ⟨inner k x hk hx,PRF.funWord_length _⟩)
    (fun k x hk hx => ⟨outer k x hk hx,PRF.funWord_length _⟩) A
  simp only [Nat.min_eq_left hw] at prev
  have real := ECBCKeySplit.split bits c.keyLen m n w hn hw f g B
  let U := Probability.PMF.uniformOfFintype (Block m → Block w)
  have ideal := ECBCKeySplit.observable bits κ m w B U
  change outputsOne (PRF.prfExp b (PRF.idealFun b) B)=_ at ideal
  have rates := ECBCTwoRates.bound hw (ECBCFixedPadding.embed (m:=m) hn)
    ((uniformWord c.keyLen).map f) ((uniformWord c.keyLen).map g) B (PRF.paramsWord b) space δ η hδ hη F H
  dsimp only at real rates
  rw [←real,←ideal] at rates
  exact ⟨prev.1,prev.2.1,prev.2.2.trans (add_le_add rates (le_refl ((1/2:ℝ)^w)))⟩
end Foundations.ECBCPrimitiveForgery
