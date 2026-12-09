import Definitions.Def_Foundations_RandomPrefixGuard
import Definitions.Def_Foundations_MaskedLastPrefix

/-! # Prefix conflicts along an independent adaptive transcript
The ideal replies and private coins select the transcript before the independent
encoding key is exposed. Each pair of different messages is charged once. -/
namespace Foundations.RandomPrefixRisk
open SigabaNeo Cslib RandomPrefixGuard MeasureTheory

theorem list_bound {M K X : Type} (μ : PMF K) (e : K → M → X) (r : X → X → Prop)
    (sym : Symmetric r) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ x y, x ≠ y → prob μ (fun k => r (e k x) (e k y)) ≤ ε)
    (xs : List M) :
    prob μ (fun k => Bad (fun x y => r (e k x) (e k y)) xs) ≤ (xs.length.choose 2 : ℝ)*ε := by
  classical
  letI : MeasurableSpace K := ⊤
  have eq (P : K → Prop) : prob μ P = μ.toMeasure.real {k | P k} := by
    unfold prob Measure.real
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]
  let pairs := (Finset.univ : Finset (Fin xs.length × Fin xs.length)).filter (fun i => i.1 < i.2)
  let E := fun i : Fin xs.length × Fin xs.length => {k | xs.get i.1 ≠ xs.get i.2 ∧ r (e k (xs.get i.1)) (e k (xs.get i.2))}
  have sub : {k | Bad (fun x y => r (e k x) (e k y)) xs} ⊆ ⋃ i ∈ pairs, E i := by
    rintro k ⟨x,hx,y,hy,ne,rel⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    have ij : i ≠ j := fun h => ne (congrArg _ h)
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,ne,rel⟩
    · exact Set.mem_iUnion₂.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩,ne.symm,sym rel⟩
  rw [eq]
  calc
    _ ≤ _ := measureReal_mono (μ:=μ.toMeasure) sub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le pairs E
    _ ≤ ∑ _i ∈ pairs, ε := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : xs.get i.1 = xs.get i.2
      · have empty : E i = ∅ := by ext k; change (_ ≠ _ ∧ _) ↔ False; simp only [h,ne_self_iff_false,false_and]
        simpa only [empty,measureReal_empty] using hn
      · change μ.toMeasure.real {k | xs.get i.1 ≠ xs.get i.2 ∧ r (e k (xs.get i.1)) (e k (xs.get i.2))} ≤ ε
        simpa only [ne_eq,h,not_false_eq_true,true_and,←eq] using pair _ _ h
    _ = _ := by simp [pairs,Fintype.card_product_filter_lt]

theorem mixed {M K X : Type} (μ : PMF K) (e : K → M → X) (r : X → X → Prop)
    (sym : Symmetric r) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ x y, x ≠ y → prob μ (fun k => r (e k x) (e k y)) ≤ ε)
    (Q : ℕ) (D : PMF (List M)) (limit : ∀ xs ∈ D.support, xs.length ≤ Q) :
    prob (D.bind fun xs => μ.map fun k => @decide (Bad (fun x y => r (e k x) (e k y)) xs) (Classical.propDecidable _))
      (·=true) ≤ (Q.choose 2 : ℝ)*ε := by
  classical
  unfold prob
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' xs, D xs * ENNReal.ofReal ((Q.choose 2 : ℝ)*ε) := by
      apply ENNReal.tsum_le_tsum
      intro xs
      by_cases hs : xs ∈ D.support
      · apply mul_le_mul_of_nonneg_left _ zero_le
        rw [PMF.toOuterMeasure_map_apply]
        apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr
        have h := list_bound μ e r sym ε hn pair xs
        have g : (xs.length.choose 2 : ℝ)*ε ≤ (Q.choose 2 : ℝ)*ε := by gcongr; exact limit xs hs
        simpa [prob,Set.preimage] using h.trans g
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

end Foundations.RandomPrefixRisk
