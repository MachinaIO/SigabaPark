import Definitions.Def_Foundations_CMACBaseView
import Definitions.Def_Foundations_CMACCallerPackage

/-! # Acceptance rates for the single-key complete-block CMAC experiment -/
namespace Foundations.CMACCombinedRates
open SigabaNeo Cslib Turing Crypto EncodedPRF PrefixCBCExpansion
open PRFMAC PRFMAC.TapeRed
abbrev W := List Bool
noncomputable def forge (s : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (hd : G.Deterministic)
    (A : Machine 1) : ℝ :=
  let n := c.blockLen
  let pm := params s c.keyLen n
  let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (CMACCallerMachine.machine p c (r++[true]) G n n)
    (CMACCallerMachine.det p c (r++[true]) G n n hd)
  prob (MAC.forgeExp pm I A) (·=true)
noncomputable def derived (s κ n : ℕ) (r : W) (g : W → Block n → Block n) (B : Machine 1) : ℝ :=
  let f := prfParams s κ n n
  let d := CMACMaskPermutation.mask (n:=n) r
  let H := BlockMACForgery.family κ (fun k => CBCFixedInputs.raw (CMACOneBlockSecurity.tag d (g k)))
  |outputsOne (PRF.prfExp f H B)-outputsOne (PRF.prfExp f (PRF.idealFun f) B)|
noncomputable def base (s κ n : ℕ) (r : W) (hr : r.length+1=n) (g : W → Block n → Block n) (B : Machine 1) : ℝ :=
  let f := prfParams s κ n n
  let a := CBCFixedView.trees n n B (PRF.paramsWord f)
  let d := CMACMaskPermutation.permutation r hr
  let t := a.map (CMACOneBlockSecurity.test d)
  let win := fun F => prob (experiment t F) (·=true)
  |win ((uniformWord κ).map g)-win (Probability.PMF.uniformOfFintype (Block n → Block n))|
theorem transfer (s κ n : ℕ) (r : W) (hr : r.length+1=n) (g : W → Block n → Block n) (B : Machine 1) :
    derived s κ n r g B ≤ base s κ n r hr g B + (B.time:ℝ)/2^n :=
  (CMACBaseView.gap s κ n B r hr g).2
theorem check (s : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (hr : r.length+1=c.blockLen)
    (G : Machine) (hd : G.Deterministic) (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) : forge s p c r G hd A ≤ derived s c.keyLen c.blockLen r g (machB s c.keyLen c.blockLen c.blockLen A)+(1/2)^c.blockLen :=
  (CMACCallerPackage.bound s p c r hr G hd g block A).2.2
end Foundations.CMACCombinedRates
