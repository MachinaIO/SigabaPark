import Definitions.Def_Foundations_CMACShiftFibre

/-! # Concrete single-key CMAC bound for two full blocks with zero first block
The first CBC round reuses the zero-block evaluation used to derive both
subkeys. This repeated input is handled exactly in the reduction. -/
namespace Foundations.CMACTwoBlock
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACOneBlockSecurity (test tag)
open CMACShiftFibre (shift)
def message {n : ℕ} (x : Block n) := PRF.funWord (0 : Block n)++PRF.funWord x
theorem word {n : ℕ} (hn : 0<n) (r : W) (g : Block n → Block n) (x : Block n) :
    CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) (message x) n =
      PRF.funWord (tag (shift r) g x) := by
  have parts : CMACRawParts.readParts n hn (message x)=([0],Sum.inl x) := by
    have more : n<(message x).length := by simp [message,PRF.funWord_length];omega
    rw [CMACRawParts.readParts,dif_pos more]
    simp only [message,List.take_left' (PRF.funWord_length (0:Block n)),List.drop_left' (PRF.funWord_length (0:Block n)),
      PRF.wordFun_funWord]
    rw [CMACRawParts.readParts]
    simp [PRF.funWord_length,PRF.wordFun_funWord]
  rw [CMACGeneralReduction.implemented]
  simp only [CMACGeneralReduction.rawTag,CMACGeneralReduction.data,parts,StandardMACPadding.classes,
    DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,List.cons_append,List.nil_append,
    cbcMacBlocks_cons,cbcMacBlocks_nil,add_zero,CMACDoubling.keys,ite_true]
  rw [List.take_of_length_le (PRF.funWord_length _).le]
  unfold tag shift CMACMaskPermutation.mask
  congr 2
  ac_rfl

theorem bound {n : ℕ} (hn : 0<n) (r : W) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let t := test (shift r) a
    let tags := F.map (fun g x => PRF.wordFun n (CMACCallerCorrect.tag n hn (r++[true])
      (CBCFixedInputs.raw g) (message x) n))
    let win := fun (H : PMF (Block n → Block n)) b => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+1) ∧
      |win tags a-win U a|≤|win F t-win U t|+(Q:ℝ)*2/2^n := by
  simpa only [word hn r,PRF.wordFun_funWord,Nat.cast_mul,Nat.cast_ofNat] using
    CMACSeedFibres.security n Q (shift r) 2 (CMACShiftFibre.fibre r hr) F a limit
end Foundations.CMACTwoBlock
