import Definitions.Def_Foundations_HashOffsetCost

/-! # Security of the dyadic DUF-to-PUF implementation
Split the binary key exactly, identify the mask with its uniform residue and
reject invalid predicted messages or noncanonical predicted tags. -/
namespace Foundations.HashOffsetImpl
open SigabaNeo SigabaNeo.Lattices.Algo Cslib HashOffsetTape CarterWegman

noncomputable def predictor {lens : Finset ℕ} (n : ℕ) (m : HashPrediction.Msg lens)
    (f : W → W × W) (t : ZMod (2^n)) : HashPrediction.Msg lens × ZMod (2^n) :=
  let a := f (wordOf n t)
  if h : UHF.IsMsg lens a.1 ∧ a.2.length=n then (⟨a.1,h.1⟩,dec n a.2) else (m,0)

theorem exact_puf (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (m : HashPrediction.Msg lens) (f : W → W × W) :
    UHF.pufLaw (target k n lens ε) (impl k n lens ε I) m.val f =
      HashPrediction.masked (source k lens n ε) I m (predictor n m f) := by
  classical
  let p := source k lens n ε
  let H := UHF.hash I (UHF.dufParamsWord p)
  let J := impl k n lens ε I
  let H' := UHF.hash J (UHF.boundParamsWord (target k n lens ε))
  unfold UHF.pufLaw HashPrediction.masked
  change ((uniformWord (k+n)).bind fun ky => (H' ky m.val).bind fun t =>
    (H' ky (f t).1).map fun v => decide (UHF.IsMsg lens (f t).1 ∧ (f t).1 ≠ m.val ∧ v = (f t).2)) = _
  rw [show uniformWord (k+n) = _ from BitString.uniformList_add k n,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro key hk
  have lk := BitString.length_of_mem_support_uniformList hk
  obtain ⟨u,hu⟩ := CarterWegmanPoly.hash_pure I (UHF.dufParamsWord p) key m.val
  have hu' : H key m.val = PMF.pure u := hu
  change UHF.hash I (UHF.dufParamsWord (source k lens n ε)) key m.val = PMF.pure u at hu
  rw [PMF.bind_map]
  dsimp only
  rw [hu,PMF.pure_bind]
  change _ = (Probability.PMF.uniformOfFintype (ZMod (2^n))).bind _
  rw [←uniform_residue,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have ly := BitString.length_of_mem_support_uniformList hy
  have eval (a : W) (ha : UHF.IsMsg lens a) :
      H' (key++y) a = (H key a).map (fun v => addTag n v y) := law k n lens ε I key y a lk ly ha
  simp only [Function.comp_apply]
  rw [eval m.val m.property,hu',PMF.pure_map,PMF.pure_bind]
  let t := addTag n u y
  have lt : t.length = n := length_addTag .. 
  have encode : wordOf n (dec n u+dec n y) = t := by
    rw [←dec_addTag,wordOf_dec (length_addTag ..)]
  change ((H' (key++y) (f t).1).map fun v =>
    decide (UHF.IsMsg lens (f t).1 ∧ (f t).1 ≠ m.val ∧ v = (f t).2)) = _
  simp only [CarterWegman.digest_eq_dec]
  change _ = (H key (predictor n m f (dec n u+dec n y)).1.val).map fun v =>
    decide ((predictor n m f (dec n u+dec n y)).1.val ≠ m.val ∧
      dec n v+dec n y = (predictor n m f (dec n u+dec n y)).2)
  by_cases ok : UHF.IsMsg lens (f t).1 ∧ (f t).2.length=n
  · have pred : predictor n m f (dec n u+dec n y) = (⟨(f t).1,ok.1⟩,dec n (f t).2) := by
      simp [predictor,encode,ok]
    rw [pred,eval _ ok.1,PMF.map_comp]
    apply congrArg (fun G => (H key (f t).1).map G)
    funext v
    have tag : addTag n v y = (f t).2 ↔ dec n v+dec n y = dec n (f t).2 :=
      ⟨fun e => by rw [←dec_addTag,e],fun e => eq_of_dec_eq (length_addTag ..) ok.2 (by rw [dec_addTag,e])⟩
    simp [Function.comp_def,ok.1,tag]
  · have pred : predictor n m f (dec n u+dec n y) = (m,0) := by simp [predictor,encode,ok]
    rw [pred,hu']
    simp only [ne_eq,not_true_eq_false,false_and,decide_false,PMF.pure_map]
    by_cases valid : UHF.IsMsg lens (f t).1
    · rw [eval _ valid,PMF.map_comp]
      apply Glue.map_eq_pure_of_support
      intro v _
      have bad : addTag n v y ≠ (f t).2 := fun eq => ok ⟨valid,eq ▸ length_addTag ..⟩
      simp [Function.comp_def,bad]
    · apply Glue.map_eq_pure_of_support
      intro v _
      simp [valid]

theorem wellFormed (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig) :
    UHF.DigestWellFormed (impl k n lens ε I) (UHF.boundParamsWord (target k n lens ε))
      (k+n) n lens := by
  intro ky m hk hm
  let key := ky.take k
  let y := ky.drop k
  have h₁ : key.length=k := by simp [key,hk]
  have h₂ : y.length=n := by simp [y,hk]
  have eq : key++y=ky := List.take_append_drop .. 
  rw [←eq,law k n lens ε I key y m h₁ h₂ hm]
  obtain ⟨u,hu⟩ := CarterWegmanPoly.hash_pure I (UHF.dufParamsWord (source k lens n ε)) key m
  rw [hu,PMF.pure_map,prob,PMF.toOuterMeasure_pure_apply]
  simp [length_addTag]

end Foundations.HashOffsetImpl
