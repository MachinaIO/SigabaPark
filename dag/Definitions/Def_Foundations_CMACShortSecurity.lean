import Definitions.Def_Foundations_CMACCallerPackage
import Definitions.Def_Foundations_CMACSeedMixture

/-! # Single-key CMAC for arbitrary adaptive short messages including the empty string
The padding is injective and the short-message subkey is the second doubling of the
same zero-block evaluation used by the block function. -/
namespace Foundations.CMACShortSecurity
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
open CMACOneBlockSecurity (tag test trace)
def paddedWord (n T : ℕ) (ht : T<n) : Relay.WordLe T ↪ Block n where
  toFun x := PRF.wordFun n (pad n x.val)
  inj' := by
    intro x y eq
    have undo (z : Relay.WordLe T) : PRF.funWord (PRF.wordFun n (pad n z.val))=pad n z.val := by
      have len : (pad n z.val).length=n := by simp [pad_len (Nat.zero_lt_of_lt ht),Nat.div_eq_of_lt (z.property.trans_lt ht)]
      exact (congrArg (fun m => PRF.funWord (PRF.wordFun m (pad n z.val))) len.symm).trans (PRF.funWord_wordFun _)
    change PRF.wordFun n (pad n x.val)=PRF.wordFun n (pad n y.val) at eq
    have raw := congrArg PRF.funWord eq
    rw [undo x,undo y] at raw
    exact Subtype.ext (by simpa only [unpad_pad (Nat.zero_lt_of_lt ht)] using congrArg SigabaNeo.Tape.Prog.unpad raw)

noncomputable def twice {n : ℕ} (r : List Bool) (hr : r.length+1=n) :=
  (CMACMaskPermutation.permutation r hr).trans (CMACMaskPermutation.permutation r hr)

theorem word (n T : ℕ) (ht : T<n) (r : List Bool) (hr : r.length+1=n) (g : Block n → Block n) (x : Relay.WordLe T) :
    CMACCallerCorrect.tag n (Nat.zero_lt_of_lt ht) (r++[true]) (CBCFixedInputs.raw g) x.val n =
      PRF.funWord (tag (twice r hr) g (paddedWord n T ht x)) := by
  have hn := Nat.zero_lt_of_lt ht
  have hx := x.property.trans_lt ht
  let a : {w : List Bool // w.length<n} := ⟨x.val,hx⟩
  have z : CMACStandardMachine.zero n=PRF.funWord (0 : Block n) := by
    symm;apply List.ext_getElem <;> simp [PRF.funWord,CMACStandardMachine.zero] <;> intros <;> rfl
  have parts : CMACRawParts.readParts n hn x.val=([],Sum.inr a) := by
    rw [CMACRawParts.readParts];simp [not_lt.mpr hx.le,hx.ne,a]
  simp only [CMACCallerCorrect.tag,CMACStandardMachine.blocks,parts,StandardMACPadding.classes,DualFinalMask.enc,DualFinalMask.key,
    MaskedLastPrefix.encode,List.nil_append,List.map_singleton,CBCTagTape.digest,List.foldl_cons,List.foldl_nil,
    z,CBCFixedInputs.raw,PRF.wordFun_funWord,CMACDoubling.keys,Bool.false_eq_true,ite_false,IndexedParityTape.xor,add_zero]
  rw [List.take_of_length_le (PRF.funWord_length _).le]
  change PRF.funWord (g (paddedWord n T ht x+PRF.wordFun n (CMACDoubling.double (r++[true]) (CMACDoubling.double (r++[true]) (PRF.funWord (g 0))))))=_
  change _=PRF.funWord (g (paddedWord n T ht x+CMACMaskPermutation.mask r (CMACMaskPermutation.mask r (g 0))))
  conv_rhs => rw [CMACMaskPermutation.mask,CMACMaskPermutation.inverse_image r hr]

theorem security (n T Q : ℕ) (ht : T<n) (r : List Bool) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Relay.WordLe T) (Block n)) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let e := paddedWord n T ht
    let d := twice r hr
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    let t := test d (forward e a)
    let win := fun {X : Type} (H : PMF (X → Block n)) (b : Tree X (Block n)) => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+1) ∧
      |win (F.map fun g => tag d g ∘ e) a - win V a| ≤ |win F t-win U t|+(Q:ℝ)/2^n := by
  let e := paddedWord n T ht
  let d := twice r hr
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
  let b := forward e a
  have dep (f) : (transcript f b).2.length≤Q := by simpa [b,forward_trace] using limit (f ∘ e)
  have h := CMACSeedPoint.point d b Q dep
  have gap : |prob ((U.map (tag d)).map fun f => (transcript f b).1) (·=true) -
      prob (U.map fun f => (transcript f b).1) (·=true)| ≤ (Q:ℝ)/2^n := by
    rw [CMACOneBlockSecurity.distribution,PMF.map_bind]
    simpa only [PMF.map_comp,Function.comp_def,U] using h
  have norm : U.map (fun f => f ∘ e)=V := Probability.PMF.uniformOfFintype_pi_map_comp_embedding e
  refine ⟨fun g => (trace d b g).2.le.trans (Nat.succ_le_succ (dep _)),?_⟩
  change |prob ((F.map fun g => tag d g ∘ e).map _) _-prob (V.map _) _| ≤ _
  rw [←norm]
  simp only [PMF.map_comp,Function.comp_def] at gap ⊢
  simp only [b,forward_trace] at gap
  change _ ≤ |prob (F.map fun g => (transcript g (test d b)).1) (·=true)-prob (U.map fun g => (transcript g (test d b)).1) (·=true)|+_
  simp only [(trace d b _).1,b,forward_trace]
  exact (abs_sub_le _ _ _).trans (add_le_add_right gap _)
end Foundations.CMACShortSecurity
