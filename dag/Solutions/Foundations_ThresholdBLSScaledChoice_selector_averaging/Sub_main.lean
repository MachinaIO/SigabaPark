import Definitions.Def_Foundations_ThresholdBLSScaledChoice

namespace Foundations.ThresholdBLSScaledChoice
open Cslib Probability.PMF

theorem _root_.solution {X Y Z : Type} (s : ℝ) (hs : 0≤ s) (μ : PMF X) (f : X → PMF Y) (g : X → PMF Z)
    (p : Y → Prop) (q : Z → Prop) (h : ∀ x∈μ.support,s*prob (f x) p≤prob (g x) q) :
    s*prob (μ.bind f) p≤prob (μ.bind g) q := by
  apply Foundations.ThresholdBLSScaledChoice.bind <;> assumption
end Foundations.ThresholdBLSScaledChoice
