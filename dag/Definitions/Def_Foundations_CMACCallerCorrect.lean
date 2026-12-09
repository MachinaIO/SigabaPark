import Definitions.Def_Foundations_CMACCallerMachine
import Definitions.Def_Foundations_BlockMACPackageCorrect

/-! # Packaged CMAC verification and complete-block forgery with the single-key tag table -/
namespace Foundations.CMACCallerCorrect
open SigabaNeo SigabaNeo.Tape Cslib Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CMACCallerMachine (machine)
abbrev W := List Bool

def tag (n : ℕ) (hn : 0<n) (r : W) (f : W → W) (q : W) (w : ℕ) :=
  let z := CMACStandardMachine.zero n
  (CBCTagTape.digest f z (CMACStandardMachine.blocks n hn r (f z) q)).take w

theorem size (n : ℕ) (hn : 0<n) (r : W) (f : W → W) (hf : ∀ z : W,z.length=n → (f z).length=n)
    (q : W) (w : ℕ) : (tag n hn r f q w).length=min w n := by
  unfold tag
  rw [List.length_take,BlockTagStages.digest_width n f hf _ (by simp [CMACStandardMachine.zero]) _
    (by intro z hz;obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz;exact PRF.funWord_length _)]

noncomputable def system (bits T : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W)
    (G : Machine) (w : ℕ) (hd : G.Deterministic) := BlockMACPackage.impl
      (⟨bits,c.keyLen,Finset.range (T+1)⟩ : MAC.Params) (Cipher.paramsWord p)
      (machine p c r G T w) (CMACCallerMachine.det p c r G T w hd)

theorem correct (bits T : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (w : ℕ)
    (hd : G.Deterministic) (hn : 0<c.blockLen) (g : W → W → W)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen) :
    MAC.Correct ⟨bits,c.keyLen,Finset.range (T+1)⟩ (system bits T p c r G w hd) := by
  apply BlockMACPackageCorrect.correct _ _ (machine p c r G T w) (CMACCallerMachine.det p c r G T w hd)
    (fun k q => tag c.blockLen hn r (g k) q w)
  intro k q hk hq
  exact CMACCallerMachine.law p c r k G T w hk hn (g k) (fun x hx => block k x hk hx) q
    (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
end Foundations.CMACCallerCorrect
