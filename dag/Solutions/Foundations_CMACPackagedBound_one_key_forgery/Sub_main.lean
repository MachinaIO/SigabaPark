import Definitions.Def_Foundations_CMACPackagedBound

open Foundations
open SigabaNeo Cslib Turing
open PrefixCBCExpansion (Block)
open CMACCombinedRates (W forge base)
open PRFMAC.TapeRed (machB)
open Foundations.CMACPackagedBound

theorem solution (s : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (hr : r.length+1=c.blockLen)
    (G : Machine) (hd : G.Deterministic) (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) :
    let B := machB s c.keyLen c.blockLen c.blockLen A
    forge s p c r G hd A ≤ base s c.keyLen c.blockLen r hr g B + (B.time:ℝ)/2^c.blockLen + (1/2)^c.blockLen := by
  exact Foundations.CMACPackagedBound.security s p c r hr G hd g block A
