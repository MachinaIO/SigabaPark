import Definitions.Def_Foundations_CBCBranchSecurity
import Definitions.Def_Foundations_CBCEncodedForgery

/-! # Packaged CBC forgery bound with prefix-freeness on each checking-machine history -/
namespace Foundations.CBCBranchForgery
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CBCEncodedInputs (request)
open CBCEncodedForgery (W)

theorem bound (s m L : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (hn : 0<c.blockLen)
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
  let n := c.blockLen
  let B := machB s c.keyLen m n A
  let f := fun k (q : W) => PRF.funWord (cbcMacFinite (g k) (e (PRF.wordFun m q)))
  let F := (uniformWord c.keyLen).map g
  have h := BlockMACForgery.bound s c.keyLen m n (Cipher.paramsWord p) (CBCEncodedMAC.machine p c m L M G)
    (CBCEncodedMAC.det p c m L M G md gd) f (fun k q hk hq => ⟨
    CBCEncodedMAC.law p c m L M G hn e k q hk hq (enc q) (g k) (fun z hz => base k z hk hz),PRF.funWord_length _⟩) A
  have b := CBCBranchSecurity.security s c.keyLen m n L hn e M B (fun q _ => enc q) pf F
  have family : (F.map (fun t => cbcMacFinite t ∘ e)).map PRF.applyFun=BlockMACForgery.family c.keyLen f := by
    simp only [F,BlockMACForgery.family,PMF.map_comp];rfl
  obtain ⟨cc,cost,forge⟩ := h
  obtain ⟨budget,gap⟩ := b
  rw [family] at gap
  refine ⟨cc,?_,forge.trans (add_le_add_left gap _)⟩
  rw [Nat.mul_assoc _ (redFactor ..)]
  exact budget.trans (Nat.mul_le_mul_left _ cost)
end Foundations.CBCBranchForgery
