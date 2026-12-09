import Definitions.Def_Foundations_GrayChecksumGame

/-! The extra point represents the seed address of one-key PMAC.
Injectivity on the queried messages together with this point controls both
ordinary outer collisions and a padded-final query at the seed address. -/
namespace Foundations.GrayPaddedRisk
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion GrayChecksumGame HashComposeTrace
abbrev Mixed (n L : ℕ) := {m : Bool × Message n L // m.1 = true ∨ m.2.2 ≠ 0}
noncomputable def key {n L : ℕ} (f : Idx n L → Block n) (m : Mixed n L) :
    Bool × Block n := (m.val.1, digest f m.val.2)
noncomputable def extended {n L : ℕ} (f : Idx n L → Block n) :
    Option (Mixed n L) → Bool × Block n := Option.elim' (false,0) (key f)

private theorem againstSeed {n L : ℕ} (m : Mixed n L) :
    prob (Probability.PMF.uniformOfFintype (Idx n L → Block n))
      (fun f => key f m=(false,0)) ≤ 1/(2:ℝ)^n := by
  classical
  rcases m with ⟨⟨c,x⟩,ok⟩
  cases c with
  | true => simp [key,prob]
  | false =>
    let y : Message n L := (fun _ => none,0)
    have ne : x ≠ y := fun h => (ok.resolve_left (by simp)) (congrArg Prod.snd h)
    have nilpos : HashIndexedXor.positions y.1 = ∅ := by ext z; simp [HashIndexedXor.positions,y]
    have zero (f : Idx n L → Block n) : digest f y=0 := by simp [digest,HashIndexedXor.sumHom,nilpos,y]
    simpa only [key,Prod.mk.injEq,true_and,zero] using GrayChecksumGame.pair x y ne

theorem pair {n L : ℕ} (u v : Option (Mixed n L)) (ne : u ≠ v) :
    prob (Probability.PMF.uniformOfFintype (Idx n L → Block n))
      (fun f => extended f u=extended f v) ≤ 1/(2:ℝ)^n := by
  classical
  rcases u with _ | x <;> rcases v with _ | y
  · exact (ne rfl).elim
  · simpa only [extended,Option.elim',eq_comm (a := (false,(0:Block n)))] using againstSeed y
  · exact againstSeed x
  · by_cases hc : x.val.1 = y.val.1
    · have hne : x.val.2 ≠ y.val.2 := fun h => ne (congrArg some (Subtype.ext (Prod.ext hc h)))
      simpa only [extended,Option.elim',key,Prod.mk.injEq,hc,true_and] using GrayChecksumGame.pair _ _ hne
    · simp [extended,Option.elim',key,hc,prob]

noncomputable def bad {n L : ℕ} (f : Idx n L → Block n) (v : View (Mixed n L) (Block n)) :=
  ¬Set.InjOn (extended f) ((insert none ((v.2.map (some ∘ Prod.fst)).toFinset)) : Finset _) 

set_option maxHeartbeats 1600000 in
theorem adaptive {n L : ℕ} (a : Tree (Mixed n L) (Block n)) (Q : ℕ)
    (cap : ∀ g,(record g a).2.length ≤ Q) :
    let H := Probability.PMF.uniformOfFintype (Idx n L → Block n)
    let U := Probability.PMF.uniformOfFintype ((Bool × Block n) → Block n)
    prob (H.bind fun f => U.map fun g => (f,record (g ∘ key f) a))
      (fun z => ∃ m ∈ z.2.2.map Prod.fst, key z.1 m=(false,0)) ≤ ((Q+1).choose 2 : ℝ)/2^n := by
  classical
  intro H U
  let V := Probability.PMF.uniformOfFintype (Mixed n L → Block n)
  let R := H.bind fun f => (U.map (fun g => record (g ∘ key f) a)).map (f,·)
  let I := H.bind fun f => (V.map (fun g => record g a)).map (f,·)
  let B := fun z : (Idx n L → Block n) × View (Mixed n L) (Block n) => bad z.1 z.2
  have member (v : View (Mixed n L) (Block n)) (m : Mixed n L) (hm : m ∈ v.2.map Prod.fst) :
      some m ∈ insert none ((v.2.map (some ∘ Prod.fst)).toFinset) := by
    rcases List.mem_map.mp hm with ⟨z,hz,rfl⟩
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have agree (z) (hz : ¬ B z) : R z=I z := by
    unfold R I
    rw [Probability.PMF.bind_map_prodMk_apply,Probability.PMF.bind_map_prodMk_apply]
    congr 1
    apply atom
    have hi := not_not.mp (show ¬ ¬ _ from hz)
    intro x hx y hy e
    exact Option.some.inj (hi (member _ _ (List.mem_toFinset.mp hx)) (member _ _ (List.mem_toFinset.mp hy)) e)
  have mass : R.toOuterMeasure {z | ¬B z}=I.toOuterMeasure {z | ¬B z} := by
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply tsum_congr
    intro z
    by_cases h : B z <;> simp [Set.indicator,h,agree z]
  have tot := Probability.PMF.toOuterMeasure_toReal_add_compl R {z | B z}
  have tot' := Probability.PMF.toOuterMeasure_toReal_add_compl I {z | B z}
  change _ + (R.toOuterMeasure {z | ¬B z}).toReal = 1 at tot
  rw [mass] at tot
  change _ + (I.toOuterMeasure {z | ¬B z}).toReal = 1 at tot'
  have same : prob R B = prob I B := by unfold prob; linarith
  have joint : R=H.bind fun f => U.map fun g => (f,record (g ∘ key f) a) := by simp [R,PMF.map_comp,Function.comp_def]
  rw [←joint]
  apply le_trans (b := prob R B)
  · unfold prob
    apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    apply R.toOuterMeasure.mono
    rintro ⟨f,v⟩ ⟨m,hm,he⟩ hi
    exact Option.some_ne_none _ (hi (member _ _ hm) (Finset.mem_insert_self ..) he)
  rw [same]
  have form : I = V.bind fun g => H.map fun f => (f,record g a) := by
    unfold I
    simp only [PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]
    exact PMF.bind_comm ..
  unfold prob
  rw [form]
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp
  apply Probability.PMF.toOuterMeasure_bind_le
  intro g
  rw [PMF.toOuterMeasure_map_apply]
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr
  apply (HashComposeSecurity.collision H extended _ pair (insert none (((record g a).2.map (some ∘ Prod.fst)).toFinset))).trans
  rw [mul_one_div]; gcongr
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((List.toFinset_card_le _).trans (by simpa using cap g)) _)
end Foundations.GrayPaddedRisk
