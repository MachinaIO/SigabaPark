import Definitions.Def_Foundations_BlockMACForgery

open Foundations
open SigabaNeo Cslib PRFMAC PRFMAC.TapeRed
open Foundations.BlockMACForgery

theorem solution (bits κ n w : ℕ) (b : W) (M : Machine) (hd : M.Deterministic)
    (tag : W → W → W) (law : ∀ k m : W,k.length=κ → m.length=n →
      M.run (encodeTuple [b,k,m])=PMF.pure (encodeTuple [tag k m]) ∧ (tag k m).length=w)
    (A : Machine 1) :
    let p := params bits κ n
    let f := prfParams bits κ n w
    let I := BlockMACPackage.impl p b M hd
    let B := machB bits κ n w A
    MAC.Correct p I ∧ B.cost ≤ redFactor bits κ n w * A.cost ∧
      prob (MAC.forgeExp p I A) (·=true) ≤
        |outputsOne (PRF.prfExp f (family κ tag) B) - outputsOne (PRF.prfExp f (PRF.idealFun f) B)| + (1/2)^w := by
  exact Foundations.BlockMACForgery.bound bits κ n w b M hd tag law A
