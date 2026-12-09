import Definitions.Def_Foundations_ThresholdBLSAccountEndpoint

/-! Integrate a pointwise success bound over an arbitrary selector distribution without
introducing a loss for choosing a roster or for choosing a coalition. -/
namespace Foundations.ThresholdBLSScaledChoice
open Cslib Probability.PMF
theorem bind {X Y Z : Type} (s : ℝ) (hs : 0≤s) (μ : PMF X) (f : X → PMF Y) (g : X → PMF Z)
    (p : Y → Prop) (q : Z → Prop) (h : ∀ x∈μ.support,s*prob (f x) p≤prob (g x) q) :
    s*prob (μ.bind f) p≤prob (μ.bind g) q := by
  unfold prob at *
  rw [←ENNReal.toReal_ofReal hs,←ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro x
  dsimp only
  by_cases hx : x∈μ.support
  · rw [mul_left_comm]
    apply mul_le_mul_right
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (toOuterMeasure_ne_top _ _))
      (toOuterMeasure_ne_top _ _)).mp
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs] using h x hx
  · simp [(μ.apply_eq_zero_iff _).2 hx]
theorem survival (t : ℕ) : 0≤ThresholdBLSCoins.survival t := by
  unfold ThresholdBLSCoins.survival
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
end Foundations.ThresholdBLSScaledChoice
