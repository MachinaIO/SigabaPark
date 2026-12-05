import Definitions.Def_Foundations_CMACCellFibres
import Definitions.Def_Foundations_CMACPairCount

/-! Explicit unrestricted multiblock CMAC smoothing for every odd width-matched
feedback polynomial. The bound is independent of the number of admissible raw messages. -/
namespace Foundations.CMACSeedIndependent
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSymbolicPrefix
open CMACCellFibres (value vector bit)
def symbolic {n T} (hn : 0<n) : CMACIdealAddresses.Input T → List (Cell n)
  | none => [plain 0]
  | some q => code (StandardMACPadding.classes hn (CMACRawParts.readParts n hn q.val))

theorem unrelated {n T} (hn : 0<n) (u v : CMACIdealAddresses.Input T) (ne : u≠v) :
    ¬ ((symbolic hn u).IsPrefix (symbolic hn v) ∨ (symbolic hn v).IsPrefix (symbolic hn u)) := by
  cases u with
  | none => cases v with
            | none => exact False.elim (ne rfl)
            | some v => exact seed_separate _
  | some u =>
    cases v with
    | none => exact fun h => seed_separate _ h.symm
    | some v =>
      intro h;apply ne;apply congrArg some
      apply (CMACRawParts.embedding n T hn).injective
      apply StandardMACPadding.classes_inj hn
      exact h.elim (unique _ _) (fun h => (unique _ _ h).symm)

theorem evaluated {n T} (hn : 0<n) (r : List Bool) (hr : r.length+1=n)
    (s : Block n) (u : CMACIdealAddresses.Input T) :
    (symbolic hn u).map (value r s)=cbcInputBlocks (CMACPairCount.loc hn (r++[true]) s u) := by
  cases u with
  | none => simp [symbolic,value,vector,plain,bit,CMACPairCount.loc,CMACSeedTranscript.address,CMACNormalizedGame.seed,cbcInputBlocks,List.ofFn_succ]
  | some q =>
    change (code _).map _=cbcInputBlocks (CMACNormalizedGame.code hn (r++[true]) s q)
    rw [CMACNormalizedGame.code,CMACNormalizedGame.unpack]
    unfold CMACGeneralReduction.data
    generalize StandardMACPadding.classes hn (CMACRawParts.readParts n hn q.val)=msg
    obtain ⟨b,xs,x⟩ := msg
    have kp (i : Bool) : PRF.wordFun n (CMACDoubling.keys (r++[true]) (PRF.funWord s) i)=
        if i then CMACMaskPermutation.mask r s else CMACMaskPermutation.mask r (CMACMaskPermutation.mask r s) := by
      cases i
      · change _=PRF.wordFun n (CMACDoubling.double _ (PRF.funWord (CMACMaskPermutation.mask r s)))
        rw [CMACMaskPermutation.inverse_image r hr];rfl
      · rfl
    have vals (xs : List (Block n)) : (xs.map plain).map (value r s)=xs := by
      simp [List.map_map,Function.comp_def,value,vector,bit,plain]
    cases xs with
    | nil => cases b <;> simp [code,value,vector,last,bit,DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,CMACNormalizedGame.normalize,kp]
    | cons a xs =>
      by_cases h : a=0
      · subst a;cases xs with
        | nil => cases b <;> simp [code,tailCode,flagFirst,value,vector,last,mark,bit,DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,CMACNormalizedGame.normalize,kp,add_comm,add_left_comm,add_assoc]
        | cons c cs => cases b <;> simp [code,tailCode,flagFirst,plain,value,vector,last,mark,bit,DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,CMACNormalizedGame.normalize,kp,vals,add_comm,List.map_map,Function.comp_def]
      · cases xs <;> cases b <;> simp [code,h,tailCode,value,vector,plain,last,bit,DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,CMACNormalizedGame.normalize,kp,vals,List.map_map,Function.comp_def]

theorem witness {α β κ : Type} [DecidableEq α] (f : κ → α → β) (xs ys : List α)
    (ne : ¬(xs.IsPrefix ys ∨ ys.IsPrefix xs)) :
    ∃ x y : α, x≠y ∧ ∀ k, ((xs.map (f k)).IsPrefix (ys.map (f k)) ∨ (ys.map (f k)).IsPrefix (xs.map (f k))) →
      f k x=f k y := by
  induction xs generalizing ys with
  | nil => simp at ne
  | cons x xs ih =>
    cases ys with
    | nil => simp at ne
    | cons y ys =>
      by_cases h : x=y
      · subst y
        obtain ⟨v,w,vw,eq⟩ := ih ys (by simpa using ne)
        exact ⟨v,w,vw,fun k h => eq k (by simpa using h)⟩
      · refine ⟨x,y,h,fun k p => ?_⟩
        simpa using p.elim (fun t => t.getElem (i:=0) (by simp)) (fun t => (t.getElem (i:=0) (by simp)).symm)

theorem peak {n T} (hn : 0<n) (r : List Bool) (hr : r.length+1=n) :
    CMACPairCount.peak T hn (r++[true])≤4 := by
  classical
  apply Finset.sup_le
  rintro ⟨u,v⟩ _
  split
  · decide
  · rename_i ne
    obtain ⟨x,y,hxy,eq⟩ := witness (value r) _ _ (unrelated hn u v ne)
    apply le_trans _ (CMACCellFibres.cell r hr x y hxy)
    apply Finset.card_le_card
    intro s hs
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,eq s ?_⟩
    simp only [evaluated hn r hr];exact (Finset.mem_filter.mp hs).2

theorem smoothing {n T} (hn : 0<n) (r : List Bool) (hr : r.length+1=n)
    (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + 12*((Q+1).choose 2:ℝ)/2^n := by
  apply (CMACPairCount.smoothing hn (r++[true]) a Q limit).trans
  have h : (CMACPairCount.peak T hn (r++[true]):ℝ)≤4 := by exact_mod_cast peak (T:=T) hn r hr
  apply add_le_add_right
  calc _ ≤ 3*((Q+1).choose 2:ℝ)*(4/2^n) := by gcongr
       _ = _ := by ring
end Foundations.CMACSeedIndependent
