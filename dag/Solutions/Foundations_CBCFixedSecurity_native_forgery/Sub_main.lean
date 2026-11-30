import Definitions.Def_Foundations_CBCFixedSecurity

open Foundations
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CBCOracleTagReduction (reduction factor)
open Foundations.CBCFixedSecurity

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (L s : ℕ) (G : Machine) (hd : G.Deterministic)
    (hn : 0<c.blockLen) (g : W → W → W)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen)
    (A : Machine 1) :
    let n := c.blockLen
    let m := n*(L+1)
    let pm := params s c.keyLen m
    let pf := prfParams s c.keyLen m n
    let pb := prfParams s c.keyLen n n
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (CBCTagMachine.machine p c (L+1) G) (CBCFixedForgery.det p c (L+1) G hd)
    let B := machB s c.keyLen m n A
    let C := reduction n (L+1) (PRF.paramsWord pf) B
    MAC.Correct pm I ∧ C.cost ≤ factor n (L+1) (PRF.paramsWord pf)*redFactor s c.keyLen m n*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        |outputsOne (PRF.prfExp pb (BlockMACForgery.family c.keyLen g) C) -
         outputsOne (PRF.prfExp pb (PRF.idealFun pb) C)| +
        (B.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n) + (1/2)^n := by
  exact Foundations.CBCFixedSecurity.bound p c L s G hd hn g block A
