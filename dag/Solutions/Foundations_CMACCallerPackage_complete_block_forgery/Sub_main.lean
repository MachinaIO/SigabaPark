import Definitions.Def_Foundations_CMACCallerPackage

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CMACCallerMachine (machine)
open CMACCallerCorrect (tag)
open Foundations.CMACCallerPackage

theorem solution (bits : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (hr : r.length+1=c.blockLen)
    (G : Machine) (hd : G.Deterministic) (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) :
    let n := c.blockLen
    let pm := PRFMAC.params bits c.keyLen n
    let pf := prfParams bits c.keyLen n n
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c (r++[true]) G n n) (CMACCallerMachine.det p c (r++[true]) G n n hd)
    let B := machB bits c.keyLen n n A
    let d := CMACMaskPermutation.mask (n:=n) r
    let H := BlockMACForgery.family c.keyLen (fun k => CBCFixedInputs.raw (CMACOneBlockSecurity.tag d (g k)))
    MAC.Correct pm I ∧ B.cost ≤ redFactor bits c.keyLen n n * A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        |outputsOne (PRF.prfExp pf H B)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) B)| + (1/2)^n := by
  exact Foundations.CMACCallerPackage.bound bits p c r hr G hd g block A
