import Definitions.Def_LatticeAttack_Research_Wall1_TripleInputFiberCount
import Definitions.Def_LatticeAttack_Research_Wall1_SlackTripleEnvelope

set_option autoImplicit true

/-! Actual triple probability defects have a certified total absolute mass. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy TripleHitSeries CubicLogDefect
open ControlledPlane TerminalProjection
open scoped Classical

theorem slack_groupedTripleRankError_eq_defect (s : Fin 3 → Fin 119 → ℤ)
    (hs : Function.Injective s) :
    groupedTripleRankError (centeredBall 119 slackRadius) s =
      slackTripleDefect (s 0) (s 1) (s 2) := by
  have hout := fun (z : Candidate 119) (hz : z ∈ centeredBall 119 slackRadius) ↦ ((mem_centeredBall slackRadius z).mp hz).1
  rw [groupedTripleRankError_eq_probability_sub_count (by decide : 119 ≤ 512)
    _ hout s hs, tripleInputFiber_normalized_card (by decide : 119 ≤ 512) _ hout s hs]
  simp only [slackTripleDefect, eventProbability, Fin.forall_fin_succ,
    Fin.prod_univ_succ, Fin.forall_fin_zero,
    and_true, Fin.prod_univ_zero, mul_one, mul_assoc]
  apply congrArg₂ (fun a b : ℝ ↦ a - b)
  · apply congrArg AffineGraphMoments.average
    funext p
    split_ifs <;> simp_all
  · rfl

theorem slack_triple_defect_mass_le_numeric :
    ∑ s ∈ tripleInputLabels (centeredBall 119 slackRadius),
      |slackTripleDefect (s 0) (s 1) (s 2)| ≤ (2 : ℝ)/10^30 := by
  convert slack_groupedTripleRankError_sum_abs_le_numeric using 1
  apply sum_congr rfl
  intro s hs
  rw [slack_groupedTripleRankError_eq_defect s (tripleInputLabels_injective _ s hs)]

/-- Ordered input labels retain all six permutations of each three-element support. -/
theorem slack_ordered_triple_support_sum_le (n : ℕ) :
    ∑ s ∈ tripleInputLabels (centeredBall 119 slackRadius),
      |((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) (n+1) {s 0, s 1, s 2}| ≤
      (n.factorial : ℝ) * (((2 : ℝ)/10^30) * recurrenceEnvelope (9/10^300) n) := by
  have hpoint : ∀ s ∈ tripleInputLabels (centeredBall 119 slackRadius),
      |((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) (n+1) {s 0, s 1, s 2}| ≤
      (n.factorial : ℝ) * (|slackTripleDefect (s 0) (s 1) (s 2)| *
        recurrenceEnvelope (9/10^300) n) := by
    intro s hs
    have hi := tripleInputLabels_injective _ s hs
    have hc := tripleInputLabels_centered _
      (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1) s hs
    exact slack_triple_support_envelope _ _ _ (hc 0) (hc 1) (hc 2)
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hi h))
      (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hi h))
      (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hi h)) n
  apply (sum_le_sum hpoint).trans
  rw [← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right slack_triple_defect_mass_le_numeric
      (recurrenceEnvelope_nonneg _ (by positivity) n)) (Nat.cast_nonneg _)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_triple_defect_mass_le_numeric
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_ordered_triple_support_sum_le
