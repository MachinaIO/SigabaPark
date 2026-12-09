import Definitions.Def_Foundations_Game

/-! # Averaging concrete search bounds over a randomized choice of strategy -/
namespace Foundations.HashGameAverage
open scoped ENNReal

theorem mass_le {A B : Type} (μ : PMF A) (K : A → PMF B) (v : B) (c : ℝ≥0∞)
    (h : ∀ a ∈ μ.support, K a v ≤ c) : (μ.bind K) v ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, μ a * K a v ≤ ∑' a, μ a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [(PMF.apply_eq_zero_iff μ a).mpr ha,zero_mul,zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem real_le {A B : Type} (μ : PMF A) (K : A → PMF B) (v : B) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a ∈ μ.support, (K a v).toReal ≤ c) : ((μ.bind K) v).toReal ≤ c := by
  have hm := mass_le μ K v (ENNReal.ofReal c) fun a ha =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hc).mpr (h a ha)
  simpa [hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

end Foundations.HashGameAverage
