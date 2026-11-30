import Definitions.Def_Foundations_ECBCCallerPackage

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing GlueP ElGamalM GGMHM
open ECBCCallerMachine (machine tag)
open PRFMAC PRFMAC.TapeRed
open Foundations.ECBCCallerPackage

theorem solution (bits L m w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hm : m≤c.blockLen*L) (f g : W → W → W)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (f k x)) ∧ (f k x).length=c.blockLen)
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen)
    (A : Machine 1) :
    let κ := 2*c.keyLen
    let v := min w c.blockLen
    let pm := params bits κ m
    let pf := prfParams bits κ m v
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c L w G E) (det p c L w G E hd ed)
    let B := machB bits κ m v A
    let H := BlockMACForgery.family κ (fun k => tag c.blockLen hn w (f (k.take c.keyLen)) (g (k.drop c.keyLen)))
    MAC.Correct pm I ∧ B.cost ≤ redFactor bits κ m v*A.cost ∧ prob (MAC.forgeExp pm I A) (·=true) ≤
      |outputsOne (PRF.prfExp pf H B)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) B)|+(1/2)^v := by
  exact Foundations.ECBCCallerPackage.forgery bits L m w p c G E hd ed hn hm f g inner outer A
