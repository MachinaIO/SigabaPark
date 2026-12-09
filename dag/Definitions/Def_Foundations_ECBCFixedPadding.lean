import Definitions.Def_Foundations_ECBCCallerPackage
import Definitions.Def_Foundations_ECBCKeyedRelay
import Definitions.Def_Foundations_CBCWireSecurity

/-! # Identifying padded and truncated native ECBC with a two-function table
The serialized input may be empty or block aligned. Padding always reserves a
final delimiter and the word-level output contains precisely its first w bits. -/
namespace Foundations.ECBCFixedPadding
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView

def paddedInput {n m : ℕ} (hn : 0<n) (q : Block m) : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n (m/n+1)) :=
  ⟨pad n (PRF.funWord q),Finset.mem_image.mpr ⟨m/n+1,by simp,by simp [pad_len hn,PRF.funWord_length]⟩⟩
def embed {n m : ℕ} (hn : 0<n) : Block m ↪ Input n (m/n+1) :=
  (⟨paddedInput hn,by
    intro x y h
    have s := congrArg (fun v : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n (m/n+1)) =>
      SigabaNeo.Tape.Prog.unpad v.val) h
    simpa [paddedInput,unpad_pad hn,PRF.wordFun_funWord] using congrArg (PRF.wordFun m) s⟩ : Block m ↪ _).trans (CBCKeyedBlocks.embed hn)

theorem first_word {w n : ℕ} (h : w≤n) (x : Block n) :
    PRF.funWord (TruncatedCBC.first h x)=(PRF.funWord x).take w := by
  apply List.ext_getElem
  · simp [PRF.funWord_length,Nat.min_eq_left h]
  · intro i hi hj
    simp [PRF.funWord,TruncatedCBC.first]

theorem word {n m : ℕ} (hn : 0<n) (w : ℕ) (hw : w≤n) (f g : Block n → Block n) (q : Block m) :
    ECBCCallerMachine.tag n hn w (CBCFixedInputs.raw f) (CBCFixedInputs.raw g) (PRF.funWord q) =
      PRF.funWord (TruncatedCBC.first hw (g (tag f (embed hn q)))) := by
  let v := paddedInput hn q
  let u := CBCKeyedBlocks.input hn v
  have b := CBCKeyedBlocks.block_list hn v
  have undo : (blocks u).map PRF.funWord = ANSIRawMachine.chunk n hn v.val := by
    rw [show blocks u=_ from b,List.map_map]
    conv_rhs => rw [←List.map_id (ANSIRawMachine.chunk n hn v.val)]
    apply List.map_congr_left
    intro x hx
    change PRF.funWord (PRF.wordFun n x)=x
    rw [←(CBCKeyedBlocks.info hn v).2.1 x hx,PRF.funWord_wordFun]
  have zero : PRF.funWord (0 : Block n)=List.replicate n false := by
    change List.ofFn (fun _ : Fin n => false)=_;simp
  rw [first_word,ECBCCallerMachine.tag,←zero]
  change (CBCFixedInputs.raw g (CBCTagTape.digest (CBCFixedInputs.raw f) _ (ANSIRawMachine.chunk n hn v.val))).take w=_
  rw [←undo,show CBCTagTape.digest (CBCFixedInputs.raw f) (PRF.funWord 0) ((blocks u).map PRF.funWord)=_ from CBCKeyedBlocks.digest n f 0 _]
  simp only [CBCFixedInputs.raw,PRF.wordFun_funWord]
  rfl
end Foundations.ECBCFixedPadding
