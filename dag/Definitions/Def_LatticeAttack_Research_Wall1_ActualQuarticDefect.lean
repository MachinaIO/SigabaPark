import Definitions.Def_LatticeAttack_Research_Wall1_QuarticDefectEnvelope

set_option autoImplicit true

/-! Transport the quartic envelope to products of actual input-hit generating series. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset PowerSeries RawPrefixOccupancy CenteredPrefixOccupancy CoefficientMajorant
open ControlledPlane TerminalProjection TripleHitSeries CubicLogDefect
open scoped Classical

abbrev slackSeries (S : Finset (Fin 119 → ℤ)) :=
  inputHitSeries (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) S

theorem slack_triple_series_eq_parameters (a b c : Fin 119 → ℤ)
    (ha : ∀ i, -1664 ≤ a i ∧ a i ≤ 1664)
    (hb : ∀ i, -1664 ≤ b i ∧ b i ≤ 1664)
    (hc : ∀ i, -1664 ≤ c i ∧ c i ≤ 1664)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    slackSeries {a,b,c} = (1+C (slackInputProbability a)*X) *
      (1+C (slackInputProbability b)*X) * (1+C (slackInputProbability c)*X) +
        C (slackTripleDefect a b c)*X^3 := by
  have he : slackSeries {a,b,c} = tripleSeries (slackHitEvent a)
      (slackHitEvent b) (slackHitEvent c) := by
    simp [slackSeries, inputHitSeries, tripleSeries, slackHitEvent, hab, hac, hbc, mul_assoc]
  rw [he]
  unfold slackHitEvent
  rw [raw_tripleSeries_eq_perturbed (by decide : 119 ≤ 512)
    (centeredBall 119 slackRadius) a b c ha hb hc hab hac hbc]
  simp only [perturbed, baseline, slackTripleDefect, slackInputProbability, map_add, map_mul]
  ring

def actualQuarticProductDefect (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  slackSeries {s 0,s 1,s 2,s 3} * (quarticBaseline s)^2 -
    slackSeries {s 1,s 2,s 3} * slackSeries {s 0,s 2,s 3} *
    slackSeries {s 0,s 1,s 3} * slackSeries {s 0,s 1,s 2}

set_option maxHeartbeats 2000000 in
theorem actualQuarticProductDefect_eq_factored (s : Fin 4 → Fin 119 → ℤ)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664) (hi : Function.Injective s) :
    actualQuarticProductDefect s = slackFactoredQuarticDefect s := by
  have hF := slack_four_series_eq_certified_parameters s hc hi
  have h0 := slack_triple_series_eq_parameters (s 1) (s 2) (s 3)
    (hc 1) (hc 2) (hc 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h1 := slack_triple_series_eq_parameters (s 0) (s 2) (s 3)
    (hc 0) (hc 2) (hc 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h2 := slack_triple_series_eq_parameters (s 0) (s 1) (s 3)
    (hc 0) (hc 1) (hc 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h3 := slack_triple_series_eq_parameters (s 0) (s 1) (s 2)
    (hc 0) (hc 1) (hc 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  change slackSeries _ = _ at hF
  have hB : quarticBaseline s = quarticFactor s 0 * quarticFactor s 1 *
      quarticFactor s 2 * quarticFactor s 3 := by
    simp only [quarticBaseline, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change quarticFactor s 0 * (quarticFactor s 1 *
      (quarticFactor s 2 * quarticFactor s 3)) = _
    ring
  rw [actualQuarticProductDefect, hF, h0, h1, h2, h3,
    ← slack_factored_quartic_defect_identity s]
  have hd0 : slackOmittedDefect s 0 = slackTripleDefect (s 1) (s 2) (s 3) := rfl
  have hd1 : slackOmittedDefect s 1 = slackTripleDefect (s 0) (s 2) (s 3) := rfl
  have hd2 : slackOmittedDefect s 2 = slackTripleDefect (s 0) (s 1) (s 3) := rfl
  have hd3 : slackOmittedDefect s 3 = slackTripleDefect (s 0) (s 1) (s 2) := rfl
  dsimp only
  simp only [hd0, hd1, hd2, hd3, hB, quarticFactor, map_add, map_mul]
  ring

theorem quarticLabels_centered (s : Fin 4 → Fin 119 → ℤ) (hs : s ∈ quarticLabels) :
    ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664 := by
  intro j i
  obtain ⟨z, hz, he⟩ := mem_image.mp ((quadrupleInputLabels_properties _ _ hs).2 j)
  rw [← he]
  exact ((mem_centeredBall slackRadius z).mp hz).2.1 i

theorem actualQuarticProductDefect_majorized : AggregateMajorized quarticLabels
    actualQuarticProductDefect slackQuarticDefectEnvelope := by
  intro n
  have he : (∑ s ∈ quarticLabels, |coeff n (actualQuarticProductDefect s)|) =
      ∑ s ∈ quarticLabels, |coeff n (slackFactoredQuarticDefect s)| := by
    apply sum_congr rfl
    intro s hs
    rw [actualQuarticProductDefect_eq_factored s (quarticLabels_centered s hs)
      (quadrupleInputLabels_properties _ _ hs).1]
  rw [he]
  exact slack_factored_quartic_defect_majorized n

abbrev actualQuarticU (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  slackSeries {s 0,s 1,s 2,s 3} * (quarticBaseline s)^2
abbrev actualQuarticV (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  slackSeries {s 1,s 2,s 3} * slackSeries {s 0,s 2,s 3} *
    slackSeries {s 0,s 1,s 3} * slackSeries {s 0,s 1,s 2}

lemma slackSeries_constant (S : Finset (Fin 119 → ℤ)) :
    constantCoeff (slackSeries S) = 1 := inputHitSeries_constant _ _ _

lemma quarticBaseline_constant (s : Fin 4 → Fin 119 → ℤ) :
    constantCoeff (quarticBaseline s) = 1 := by
  simp [quarticBaseline, quarticFactor]

theorem actual_four_log_eq_product_difference (s : Fin 4 → Fin 119 → ℤ)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664) (hi : Function.Injective s) :
    rawFourLogDefect (by decide : 119 ≤ 512) (centeredBall 119 slackRadius)
      (s 0) (s 1) (s 2) (s 3) = logOf (actualQuarticU s) - logOf (actualQuarticV s) := by
  have hB : quarticBaseline s = quarticFactor s 0 * quarticFactor s 1 *
      quarticFactor s 2 * quarticFactor s 3 := by
    simp only [quarticBaseline, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change quarticFactor s 0 * (quarticFactor s 1 *
      (quarticFactor s 2 * quarticFactor s 3)) = _
    ring
  rw [rawFourLogDefect_eq_correction _ _ s hc hi]
  change FourLogRecurrence.correction (slackSeries _) _ (slackSeries _)
    (slackSeries _) (slackSeries _) (slackSeries _) = _
  change FourLogRecurrence.correction _
    (quarticFactor s 0 * quarticFactor s 1 * quarticFactor s 2 * quarticFactor s 3)
    _ _ _ _ = _
  rw [← hB, FourLogRecurrence.correction_eq_product_log_difference _ _ _ _ _ _
    (slackSeries_constant _) (quarticBaseline_constant s)
    (slackSeries_constant _) (slackSeries_constant _)
    (slackSeries_constant _) (slackSeries_constant _)]
  apply congrArg (fun V : PowerSeries ℝ ↦ logOf (actualQuarticU s) - logOf V)
  unfold actualQuarticV
  ring

/-- Exact derivative identity with the same actual defect whose coefficient mass is bounded. -/
theorem actual_four_log_derivative_defect (s : Fin 4 → Fin 119 → ℤ)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664) (hi : Function.Injective s) :
    derivative (rawFourLogDefect (by decide : 119 ≤ 512) (centeredBall 119 slackRadius)
      (s 0) (s 1) (s 2) (s 3)) * (actualQuarticU s * actualQuarticV s) =
      derivative (actualQuarticProductDefect s) * actualQuarticV s -
        derivative (actualQuarticV s) * actualQuarticProductDefect s := by
  rw [actual_four_log_eq_product_difference s hc hi]
  apply FourLogRecurrence.log_difference_derivative_of_defect
  · simp only [actualQuarticU, map_mul, map_pow, slackSeries_constant,
      quarticBaseline_constant, one_pow, mul_one]
  · simp only [actualQuarticV, map_mul, slackSeries_constant, mul_one]
  · rfl

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualQuarticProductDefect_eq_factored
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualQuarticProductDefect_majorized
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actual_four_log_derivative_defect
