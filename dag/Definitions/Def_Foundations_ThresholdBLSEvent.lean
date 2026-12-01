import Definitions.Def_Foundations_ThresholdBLSQuota

/-! Transfer success probabilities through arbitrary initial choices, including infinitely many encoded states. -/
namespace Foundations.ThresholdBLSEvent
open SigabaNeo Cslib Probability.PMF
theorem bind_mono {X Y Z : Type} (μ : PMF X) (f : X → PMF Y) (g : X → PMF Z)
    (p : Y → Prop) (q : Z → Prop) (h : ∀ x∈μ.support,prob (f x) p≤prob (g x) q) :
    prob (μ.bind f) p≤prob (μ.bind g) q := by
  unfold prob at *
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro x
  by_cases hx : x∈μ.support
  · apply mul_le_mul_right
    exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).1 (h x hx)
  · simp [(μ.apply_eq_zero_iff _).2 hx]

theorem lift_win {X Y : Type} (μ : PMF X) (g : X → PMF Y) (p : X → Prop) (q : Y → Prop)
    (h : ∀ x∈μ.support,p x → ∃ y,g x=PMF.pure y ∧ q y) :
    prob μ p≤prob (μ.bind g) q := by
  classical
  conv_lhs => rw [←PMF.bind_pure μ]
  apply bind_mono
  intro x hx
  by_cases ok : p x
  · obtain ⟨y,hy,yes⟩ := h x hx ok
    simp [hy,prob,PMF.toOuterMeasure_pure_apply,ok,yes]
  · simp [prob,PMF.toOuterMeasure_pure_apply,ok]

end Foundations.ThresholdBLSEvent
