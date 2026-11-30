import Definitions.Def_Foundations_ECBCMixedDomain

/-! Mixed-length ANSI padding for the packaged ECBC tag. -/
namespace Foundations.ECBCMixedWire
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView

def paddedInput {n L : ℕ} (hn : 0<n) (q : Relay.WordLe (n*L)) :
    WordHashEncoder.Domain (CBCKeyedBlocks.lengths n (L+1)) :=
  ⟨pad n q.val,Finset.mem_image.mpr ⟨q.val.length/n+1, by
    have h : q.val.length/n ≤ (n*L)/n := Nat.div_le_div_right q.property
    rw [Nat.mul_div_cancel_left _ hn] at h
    simp; omega,by simp [pad_len hn]⟩⟩

def embed {n L : ℕ} (hn : 0<n) : Relay.WordLe (n*L) ↪ Input n (L+1) :=
  (⟨paddedInput hn,by
    intro x y h
    have s := congrArg (fun v : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n (L+1)) =>
      SigabaNeo.Tape.Prog.unpad v.val) h
    exact Subtype.ext (by simpa [paddedInput,unpad_pad hn] using s)⟩ : Relay.WordLe (n*L) ↪ _).trans (CBCKeyedBlocks.embed hn)

theorem word {n L : ℕ} (hn : 0<n) (w : ℕ) (hw : w≤n) (f g : Block n → Block n) (q : Relay.WordLe (n*L)) :
    ECBCCallerMachine.tag n hn w (CBCFixedInputs.raw f) (CBCFixedInputs.raw g) q.val =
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
  rw [ECBCFixedPadding.first_word,ECBCCallerMachine.tag,←zero]
  change (CBCFixedInputs.raw g (CBCTagTape.digest (CBCFixedInputs.raw f) _ (ANSIRawMachine.chunk n hn v.val))).take w=_
  rw [←undo,show CBCTagTape.digest (CBCFixedInputs.raw f) (PRF.funWord 0) ((blocks u).map PRF.funWord)=_ from CBCKeyedBlocks.digest n f 0 _]
  simp only [CBCFixedInputs.raw,PRF.wordFun_funWord]
  rfl
end Foundations.ECBCMixedWire
