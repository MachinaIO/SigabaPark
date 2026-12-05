import Definitions.Def_Foundations_RandomPrefixRisk
import Definitions.Def_Foundations_Signature

/-! # Randomized injective prefix encodings in an adaptive oracle game
On a conflicting query, the two prefix-free programs return false and true
respectively. The ideal transcript is independent of the encoding key. -/
namespace Foundations.RandomPrefixHybrid
open SigabaNeo Cslib EncodedPRF RandomPrefixGuard MeasureTheory

noncomputable def joint {K T : Type} (μ : PMF K) (D : PMF T) := μ.bind fun k => D.map (k,·)

noncomputable def source {K M X Y : Type} (e : K → M → X) (μ : PMF K) (F : PMF (X → Y)) :=
  (joint μ F).map fun z => (z.1,z.2 ∘ e z.1)

noncomputable def guarded {K M X Y : Type} (r : X → X → Prop) (e : K → M → X) (μ : PMF K)
    (F : PMF (X → Y)) (a : Tree M Y) (b : Bool) :=
  prob (joint μ F) fun z => (transcript z.2 (guardQuery r (e z.1) b [] a)).1=true

theorem union_le {Z : Type} (D : PMF Z) (A B C : Z → Prop)
    (h : ∀ z, A z → B z ∨ C z) : prob D A ≤ prob D B + prob D C := by
  unfold prob
  apply ENNReal.toReal_le_add _ (Probability.PMF.toOuterMeasure_ne_top _ _) (Probability.PMF.toOuterMeasure_ne_top _ _)
  exact (D.toOuterMeasure.mono (show {z | A z} ⊆ {z | B z} ∪ {z | C z} from h)).trans
    (measure_union_le (μ := D.toOuterMeasure) _ _)

end Foundations.RandomPrefixHybrid
