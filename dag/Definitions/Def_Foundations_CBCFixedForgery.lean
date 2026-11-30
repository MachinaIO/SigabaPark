import Definitions.Def_Foundations_BlockMACForgery
import Definitions.Def_Foundations_ANSIRawMachine

/-! # Strong unforgeability reduction for serialized fixed-block-count CBC-MAC -/
namespace Foundations.CBCFixedForgery
open SigabaNeo Cslib Turing PRFMAC PRFMAC.TapeRed
open CBCTagMachine (machine)
abbrev W := List Bool

theorem det (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) (G : Machine) (hd : G.Deterministic) :
    (machine p c L G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact LamportEntryU.det_parse _ _ _ _ (CBCTagMachine.shape ..).2
  · apply MLoop.deterministic_loopMachine _ _ _ hd
    · exact LamportEntryU.det_parse _ _ _ _ (CBCChain.step_shape ..).2
    · exact LamportEntryU.det_parse _ _ _ _ (GGMHM.cf_frmL ..)

def tag (c : BlockCipher.Params) (hn : 0<c.blockLen) (g : W → W → W) (k m : W) :=
  CBCTagTape.digest (g k) (List.replicate c.blockLen false) (ANSIRawMachine.chunk c.blockLen hn m)

theorem bound (p : Cipher.Params) (c : BlockCipher.Params) (L bits : ℕ) (G : Machine) (hd : G.Deterministic)
    (hn : 0<c.blockLen) (g : W → W → W)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen)
    (A : Machine 1) :
    let n := c.blockLen*L
    let pm := params bits c.keyLen n
    let pf := prfParams bits c.keyLen n c.blockLen
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c L G) (det p c L G hd)
    let B := machB bits c.keyLen n c.blockLen A
    MAC.Correct pm I ∧ B.cost ≤ redFactor bits c.keyLen n c.blockLen*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        |outputsOne (PRF.prfExp pf (BlockMACForgery.family c.keyLen (tag c hn g)) B) -
         outputsOne (PRF.prfExp pf (PRF.idealFun pf) B)| + (1/2)^c.blockLen := by
  apply BlockMACForgery.bound
  intro k m hk hm
  obtain ⟨flat,width,count⟩ := ANSIRawMachine.chunks c.blockLen hn m ⟨L,hm⟩
  rw [hm,Nat.mul_div_cancel_left _ hn] at count
  have h := CBCTagMachine.law p c L G k hk hn (g k) (fun x hx => block k x hk hx) _ width count.le
  rw [flat] at h
  exact ⟨h,BlockTagStages.digest_width _ _ (fun x hx => (block k x hk hx).2) _ (by simp) _ width⟩

end Foundations.CBCFixedForgery
