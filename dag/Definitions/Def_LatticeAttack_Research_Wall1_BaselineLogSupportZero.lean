import Definitions.Def_LatticeAttack_Research_Wall1_FiveLogRatio
import Definitions.Def_LatticeAttack_Research_Wall1_FiveTupleSupportCancellation

set_option autoImplicit true

/-! Independent singleton baseline logs contribute no support of cardinality at least two. -/
noncomputable section
namespace SigabaNeo.Wall1.ExactSupportReconstruction
open Finset
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

theorem exactSupport_additive_zero (c : ι → ℝ) (W : Finset ι) (hW : 2 ≤ W.card) :
    exactSupport (fun S ↦ ∑ i ∈ S, c i) W = 0 := by
  trans exactSupport (fun S ↦ ∑ i ∈ W, if i ∈ S then c i else 0) W
  · apply exactSupport_congr
    intro S hS
    have hs := mem_powerset.mp hS
    calc
      _ = ∑ i ∈ S, if i ∈ S then c i else 0 := by simp
      _ = _ := sum_subset hs (by intro i _ hi; simp [hi])
  · rw [exactSupport_finset_sum]
    apply sum_eq_zero
    intro i _
    apply exactSupport_zero_of_supportedOn _ {i} W
    · intro S
      simp
    · intro h
      have hh := card_le_card h
      simp only [card_singleton] at hh
      omega

end SigabaNeo.Wall1.ExactSupportReconstruction
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries ExactSupportReconstruction FiveLogRatio
open scoped Classical

theorem baseline_log_exactSupport_zero (p : Fin 5 → ℝ) (W : Finset (Fin 5))
    (hW : 2 ≤ W.card) (n : ℕ) :
    exactSupport (fun S ↦ coeff n (logOf (baseline p S))) W = 0 := by
  have he (S : Finset (Fin 5)) : coeff n (logOf (baseline p S)) =
      ∑ i ∈ S, coeff n (logOf (1 + C (p i) * X)) := by
    unfold baseline
    rw [logOf_finset_prod _ _ (by intro i _; simp), map_sum]
  simp_rw [he]
  exact exactSupport_additive_zero _ W hW

/-- Removing the baseline has no effect on non-singleton exact supports. -/
theorem exactSupport_log_eq_log_defect (p : Fin 5 → ℝ)
    (F : Finset (Fin 5) → PowerSeries ℝ) (W : Finset (Fin 5))
    (hW : 2 ≤ W.card) (n : ℕ) :
    exactSupport (fun S ↦ coeff n (logOf (F S))) W =
      exactSupport (fun S ↦ coeff n (logOf (F S) - logOf (baseline p S))) W := by
  have hz := baseline_log_exactSupport_zero p W hW n
  simp only [map_sub, exactSupport, mul_sub, sum_sub_distrib] at hz ⊢
  rw [hz, sub_zero]

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.exactSupport_log_eq_log_defect
