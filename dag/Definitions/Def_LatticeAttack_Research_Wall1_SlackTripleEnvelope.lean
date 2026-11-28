import Definitions.Def_LatticeAttack_Research_Wall1_CubicRecurrenceEnvelope
import Definitions.Def_LatticeAttack_Research_Wall1_TripleProbabilityBound

set_option autoImplicit true

/-! Constructed all-order bounds for each actual three-input support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy CubicLogDefect TripleHitSeries
open ControlledPlane TerminalProjection PowerSeries

theorem slack_triple_support_envelope (s t u : Fin 119 → ℤ)
    (hs : ∀ i, -1664 ≤ s i ∧ s i ≤ 1664)
    (ht : ∀ i, -1664 ≤ t i ∧ t i ≤ 1664)
    (hu : ∀ i, -1664 ≤ u i ∧ u i ≤ 1664)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (n : ℕ) :
    |((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) (n+1) {s,t,u}| ≤
      (n.factorial : ℝ) * (|slackTripleDefect s t u| * recurrenceEnvelope (9/10^300) n) := by
  rw [rawExactSupport_triple_eq_logDefect _ _ s t u hs ht hu hst hsu htu]
  unfold rawTripleLogDefect slackTripleDefect
  apply bernoulli_logDefect_recurrence_bound _ _ _ _ (9/10^300) (by positivity)
  · exact eventProbability_nonneg
      (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) p.1 p.2 s)
  · exact eventProbability_nonneg
      (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) p.1 p.2 t)
  · exact eventProbability_nonneg
      (fun p : Sample × Column ↦ inputHit (by decide : 119 ≤ 512)
        (centeredBall 119 slackRadius) p.1 p.2 u)
  · exact slack_inputHitProbability_le_numeric s
  · exact slack_inputHitProbability_le_numeric t
  · exact slack_inputHitProbability_le_numeric u
  · exact slackTripleDefect_abs_le_numeric s t u hs ht hst

/-- The explicit pointwise defect bound can also be substituted, at every order. -/
theorem slack_triple_support_uniform_envelope (s t u : Fin 119 → ℤ)
    (hs : ∀ i, -1664 ≤ s i ∧ s i ≤ 1664)
    (ht : ∀ i, -1664 ≤ t i ∧ t i ≤ 1664)
    (hu : ∀ i, -1664 ≤ u i ∧ u i ≤ 1664)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (n : ℕ) :
    |((n+1).factorial : ℝ) * rawExactSupport (by decide : 119 ≤ 512)
      (centeredBall 119 slackRadius) (n+1) {s,t,u}| ≤
      (n.factorial : ℝ) * (((9 : ℝ)/10^300)^2 * recurrenceEnvelope (9/10^300) n) := by
  apply (slack_triple_support_envelope s t u hs ht hu hst hsu htu n).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (slackTripleDefect_abs_le_numeric s t u hs ht hst)
    (recurrenceEnvelope_nonneg _ (by positivity) n)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_triple_support_envelope
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_triple_support_uniform_envelope
