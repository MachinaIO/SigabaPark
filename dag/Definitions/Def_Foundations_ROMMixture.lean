import Definitions.Def_Foundations_Game

/-! # Averaging conditional differences over arbitrary secret and leakage laws -/
namespace Foundations.ROMMixture
open scoped ENNReal
private theorem mass_oneSide {α β : Type} (d : PMF α) (F G : α → PMF β) (v : β)
    (bad : α → ℝ≥0∞)
    (point : ∀ t ∈ d.support, F t v ≤ G t v + bad t) :
    (d.bind F) v ≤ (d.bind G) v + ∑' t, d t * bad t := by
  simp only [PMF.bind_apply,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro t
  rw [← mul_add]
  by_cases ht : t ∈ d.support
  · exact mul_le_mul' le_rfl (point t ht)
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]

theorem average {α β γ : Type} (μ : PMF α) (F G : α → PMF β) (v : β)
    (view : α → PMF γ) (event : α → Set γ)
    (point : ∀ t ∈ μ.support, |(F t v).toReal - (G t v).toReal| ≤
      ((view t).toOuterMeasure (event t)).toReal) :
    |((μ.bind F) v).toReal - ((μ.bind G) v).toReal| ≤
      prob (μ.bind fun t => (view t).map (t,·)) (fun r => r.2 ∈ event r.1) := by
  let bad := fun t => (view t).toOuterMeasure (event t)
  have bad_le (t : α) : bad t ≤ 1 := ((view t).toOuterMeasure_mono (Set.subset_univ _)).trans
    (le_of_eq (((view t).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
  have fin (t : α) : bad t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (bad_le t)
  have loss := PMF.toOuterMeasure_bind_apply μ (fun t => (view t).map (t,·))
    {r | r.2 ∈ event r.1}
  simp only [PMF.toOuterMeasure_map_apply] at loss
  unfold prob
  rw [loss]
  change _ ≤ (∑' t, μ t * bad t).toReal
  have finiteLoss : (∑' t, μ t * bad t) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc _ ≤ ∑' t, μ t * 1 := tsum_le_tsum fun t => mul_le_mul' le_rfl (bad_le t)
         _ = 1 := by simp [μ.tsum_coe]
  have side (U V : α → PMF β)
      (hb : ∀ t ∈ μ.support, (U t v).toReal ≤ (V t v).toReal + (bad t).toReal) :
      ((μ.bind U) v).toReal ≤ ((μ.bind V) v).toReal + (∑' t, μ t * bad t).toReal := by
    have he := mass_oneSide μ U V v bad fun t ht =>
      (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.mpr
        ⟨PMF.apply_ne_top _ _, fin t⟩)).mp (by
          rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (fin t)]; exact hb t ht)
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) finiteLoss]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,finiteLoss⟩) he
  apply abs_le.mpr
  constructor
  · have := side G F (fun t ht => by have := (abs_le.mp (point t ht)).1; dsimp [bad]; linarith)
    linarith
  · have := side F G (fun t ht => by have := (abs_le.mp (point t ht)).2; dsimp [bad]; linarith)
    linarith
end Foundations.ROMMixture
