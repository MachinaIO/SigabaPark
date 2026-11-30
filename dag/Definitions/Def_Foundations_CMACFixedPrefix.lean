import Definitions.Def_Foundations_CMACPrefixPair

/-! Single-key CMAC for an arbitrary fixed first full block and adaptive second blocks. -/
namespace Foundations.CMACFixedPrefix
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACPrefixPair (tag patch)
def message {n : ℕ} (z x : Block n) := PRF.funWord z++PRF.funWord x
theorem word {n : ℕ} (hn : 0<n) (r : W) (g : Block n → Block n) (z x : Block n) :
    CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) (message z x) n =
      PRF.funWord (tag z (CMACMaskPermutation.mask r) g x) := by
  have parts : CMACRawParts.readParts n hn (message z x)=([z],Sum.inl x) := by
    have more : n<(message z x).length := by simp [message,PRF.funWord_length];omega
    rw [CMACRawParts.readParts,dif_pos more]
    simp only [message,List.take_left' (PRF.funWord_length z),List.drop_left' (PRF.funWord_length z),
      PRF.wordFun_funWord]
    rw [CMACRawParts.readParts]
    simp [PRF.funWord_length,PRF.wordFun_funWord]
  rw [CMACGeneralReduction.implemented]
  simp only [CMACGeneralReduction.rawTag,CMACGeneralReduction.data,parts,StandardMACPadding.classes,
    DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,List.cons_append,List.nil_append,
    cbcMacBlocks_cons,cbcMacBlocks_nil,add_zero,CMACDoubling.keys,ite_true]
  rw [List.take_of_length_le (PRF.funWord_length _).le]
  unfold tag CMACMaskPermutation.mask
  congr 2
  ac_rfl


def test {n : ℕ} (z : Block n) (d : Block n → Block n) (a : Tree (Block n) (Block n)) : Tree (Block n) (Block n) :=
  .liftBind 0 fun s => .liftBind z fun t => forward (fun x => x+(t+d s)) a

theorem trace {n : ℕ} (z : Block n) (d : Block n → Block n) (a : Tree (Block n) (Block n)) (g : Block n → Block n) :
    (transcript g (test z d a)).1=(transcript (tag z d g) a).1 ∧
    (transcript g (test z d a)).2.length=(transcript (tag z d g) a).2.length+2 := by
  change (transcript g (forward _ a)).1=_ ∧ (0::z::(transcript g (forward _ a)).2).length=_
  rw [forward_trace]
  simp [CMACPrefixPair.tag,Function.comp_def]
  exact ⟨rfl,rfl⟩

theorem bound {n : ℕ} (hn : 0<n) (r : W) (hr : r.length+1=n) (z : Block n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let t := test z (CMACMaskPermutation.mask r) a
    let tags := F.map (fun g x => PRF.wordFun n (CMACCallerCorrect.tag n hn (r++[true])
      (CBCFixedInputs.raw g) (message z x) n))
    let win := fun (H : PMF (Block n → Block n)) b => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+2) ∧
      |win tags a-win U a|≤|win F t-win U t|+2*(Q:ℝ)/2^n := by
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let S := Probability.PMF.uniformOfFintype (Block n)
  let d : Block n → Block n := CMACMaskPermutation.mask r
  let win := fun (H : PMF (Block n → Block n)) b => prob (H.map fun f => (transcript f b).1) (·=true)
  have law (H : PMF (Block n → Block n)) : win H (test z d a)=win (H.map (tag z d)) a := by
    simp only [win,PMF.map_comp,Function.comp_def,(trace z d a _).1]
  simp only [word hn r,PRF.wordFun_funWord]
  refine ⟨fun g => (trace z d a g).2.trans_le (Nat.add_le_add_right (limit _) 2),?_⟩
  change |win (F.map (tag z d)) a-win U a| ≤ |win F (test z d a)-win U (test z d a)|+_
  rw [law F,law U]
  apply (abs_sub_le _ (win (U.map (tag z d)) a) _).trans
  apply add_le_add_right
  by_cases hz : z=0
  · subst z
    have eq (g : Block n → Block n) : tag 0 d g=CMACOneBlockSecurity.tag (CMACShiftFibre.shift r) g := by
      funext x
      rfl
    have pt := CMACSeedFibres.point (CMACShiftFibre.shift r) 2 (CMACShiftFibre.fibre r hr) a Q limit
    dsimp only at pt
    unfold win
    simp_rw [show tag (0 : Block n) d=CMACOneBlockSecurity.tag (CMACShiftFibre.shift r) from funext eq]
    rw [CMACSeedFibres.distribution,PMF.map_bind]
    simpa only [PMF.map_comp,Function.comp_def,Nat.cast_mul,Nat.cast_ofNat,mul_comm,U] using pt
  · unfold win
    rw [CMACPrefixPair.distribution z hz d,PMF.map_bind]
    let ideal := U.map fun f => (transcript f a).1
    have const : S.bind (fun _ => ideal)=ideal := PMF.bind_const ..
    rw [CarterWegman.prob_true,CarterWegman.prob_true]
    change |_-(ideal true).toReal|≤_
    rw [←const]
    apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
    intro s
    have h := CMACPrefixPair.point z s d a Q limit
    dsimp only at h
    rw [CarterWegman.prob_true,CarterWegman.prob_true] at h
    simpa only [ideal,U,PMF.map_bind,PMF.map_comp,Function.comp_def] using h
end Foundations.CMACFixedPrefix
