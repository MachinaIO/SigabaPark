import Definitions.Def_Foundations_ThresholdGapSpan

open Foundations
open Foundations.ThresholdGapSpan
open Polynomial
variable {F M : Type} [Field F] [DecidableEq M] {t : ℕ}
open Foundations.ThresholdGapSpan

theorem Foundations.ThresholdGapSpan.target_outside_span (m : M) (L : Finset F) (hz : 0 ∉ L) (ht : L.card<t)
    (seen : Set (M × F)) (hs : ∀ x, (m,x)∈seen → x∈L) :
    row (t:=t) m (0:F) ∉ Submodule.span F ((fun z : M × F => row (t:=t) z.1 z.2) '' seen) := by
  sorry
