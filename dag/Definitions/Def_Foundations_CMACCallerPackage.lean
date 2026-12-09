import Definitions.Def_Foundations_CMACCallerCorrect
import Definitions.Def_Foundations_CMACOneBlockSecurity

/-! # Packaged CMAC verification and complete-block forgery with the single-key tag table -/
namespace Foundations.CMACCallerPackage
open SigabaNeo SigabaNeo.Tape Cslib Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CMACCallerMachine (machine)
abbrev W := List Bool

open CMACCallerCorrect (tag)

theorem one (n : ℕ) (hn : 0<n) (r : W) (hr : r.length+1=n) (g : Block n → Block n) (a : Block n) :
    tag n hn (r++[true]) (CBCFixedInputs.raw g) (PRF.funWord a) n =
      PRF.funWord (CMACOneBlockSecurity.tag (CMACMaskPermutation.mask r) g a) := by
  have z : CMACStandardMachine.zero n=PRF.funWord (0 : Block n) := by
    symm;apply List.ext_getElem <;> simp [PRF.funWord,CMACStandardMachine.zero] <;> intros <;> rfl
  have parts : CMACRawParts.readParts n hn (PRF.funWord a)=([],Sum.inl a) := by
    rw [CMACRawParts.readParts];simp [PRF.funWord_length,PRF.wordFun_funWord]
  simp only [tag,CMACStandardMachine.blocks,parts,StandardMACPadding.classes,DualFinalMask.enc,DualFinalMask.key,
    MaskedLastPrefix.encode,List.nil_append,List.map_singleton,CBCTagTape.digest,List.foldl_cons,List.foldl_nil,
    z,CBCFixedInputs.raw,PRF.wordFun_funWord,CMACDoubling.keys,ite_true,IndexedParityTape.xor,add_zero]
  rw [List.take_of_length_le (PRF.funWord_length _).le]
  rfl

theorem bound (bits : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (hr : r.length+1=c.blockLen)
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
  apply BlockMACForgery.bound bits c.keyLen c.blockLen c.blockLen (Cipher.paramsWord p)
    (machine p c (r++[true]) G c.blockLen c.blockLen)
    (CMACCallerMachine.det p c (r++[true]) G c.blockLen c.blockLen hd)
    (fun k => CBCFixedInputs.raw (CMACOneBlockSecurity.tag (CMACMaskPermutation.mask r) (g k))) _ A
  intro k x hk hx
  have hn : 0<c.blockLen := by omega
  have eq := CMACCallerMachine.law p c (r++[true]) k G c.blockLen c.blockLen hk hn
    (CBCFixedInputs.raw (g k)) (fun z hz => ⟨block k z hk hz,PRF.funWord_length _⟩) x hx.le
  have h := one c.blockLen hn r hr (g k) (PRF.wordFun c.blockLen x)
  have rt : PRF.funWord (PRF.wordFun c.blockLen x)=x := by rw [←hx,PRF.funWord_wordFun]
  rw [rt] at h
  change _=PMF.pure (encodeTuple [tag c.blockLen hn (r++[true]) (CBCFixedInputs.raw (g k)) x c.blockLen]) at eq
  rw [h] at eq
  exact ⟨eq,PRF.funWord_length _⟩

end Foundations.CMACCallerPackage
