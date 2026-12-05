import Definitions.Def_Foundations_CBCBranchForgery

open Foundations
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CBCEncodedInputs (request)
open CBCEncodedForgery (W)
open Foundations.CBCBranchForgery

theorem solution (s m L : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (hn : 0<c.blockLen)
    (e : Block m ↪ CBCInput c.blockLen L)
    (M G : Machine) (md : M.Deterministic) (gd : G.Deterministic)
    (enc : ∀ q : W,M.run q=PMF.pure (request e q))
    (g : W → Block c.blockLen → Block c.blockLen)
    (base : ∀ k z : W,k.length=c.keyLen → z.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,z])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) z)))
    (A : Machine 1) (pf : CBCBranchPaths.Paths e (machB s c.keyLen m c.blockLen A)
      (PRF.paramsWord (prfParams s c.keyLen m c.blockLen))) :
    let n := c.blockLen
    let pm := params s c.keyLen m
    let b := prfParams s c.keyLen n n
    let x := PRF.paramsWord (prfParams s c.keyLen m n)
    let B := machB s c.keyLen m n A
    let C := CBCEncodedSecurity.compiled m n L M B x
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (CBCEncodedMAC.machine p c m L M G)
      (CBCEncodedMAC.det p c m L M G md gd)
    let F := ((uniformWord c.keyLen).map g).map PRF.applyFun
    MAC.Correct pm I ∧
      C.cost ≤ CBCVariableReduction.factor n L x * KeyedMachineRelay.overhead M B.time (n*L+1) n * redFactor s c.keyLen m n * A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤ |outputsOne (PRF.prfExp b F C)-outputsOne (PRF.prfExp b (PRF.idealFun b) C)|+
        (B.time:ℝ)^2*(L:ℝ)^2/(2*2^n)+(1/2)^n := by
  exact Foundations.CBCBranchForgery.bound s m L p c hn e M G md gd enc g base A pf
