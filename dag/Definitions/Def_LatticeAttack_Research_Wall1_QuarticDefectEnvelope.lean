import Definitions.Def_LatticeAttack_Research_Wall1_QuarticOmissionMass
import Definitions.Def_LatticeAttack_Research_Wall1_AggregateCoefficientMajorant
import Definitions.Def_LatticeAttack_Research_Wall1_QuarticProductDefect

set_option autoImplicit true

/-! Assemble absolute coefficient bounds for all terms of the factored quartic defect. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset PowerSeries RawPrefixOccupancy CenteredPrefixOccupancy CoefficientMajorant
open scoped Classical

abbrev quarticLabels := quadrupleInputLabels (centeredBall 119 slackRadius)
abbrev quarticFactor (s : Fin 4 → Fin 119 → ℤ) (i : Fin 4) : PowerSeries ℝ :=
  1 + C (slackInputProbability (s i)) * X
abbrev quarticBaseline (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  ∏ i : Fin 4, quarticFactor s i
abbrev quarticPairTerm (s : Fin 4 → Fin 119 → ℤ) (a b : Fin 4) : PowerSeries ℝ :=
  C (slackOmittedDefect s a * slackOmittedDefect s b) *
    (quarticBaseline s * quarticFactor s a * quarticFactor s b)
abbrev quarticTripleTerm (s : Fin 4 → Fin 119 → ℤ) (a b c : Fin 4) : PowerSeries ℝ :=
  C (slackOmittedDefect s a * slackOmittedDefect s b * slackOmittedDefect s c) *
    (quarticFactor s a * quarticFactor s b * quarticFactor s c)
abbrev quarticFourTerm (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  C (slackOmittedDefect s 0 * slackOmittedDefect s 1 *
    slackOmittedDefect s 2 * slackOmittedDefect s 3)
abbrev quarticUniformFactor : PowerSeries ℝ := 1 + C ((9 : ℝ)/10^300) * X
abbrev quarticConnectedEnvelope : PowerSeries ℝ := C ((7 : ℝ)/10^27) * quarticUniformFactor^8
abbrev quarticPairEnvelope : PowerSeries ℝ := C ((4 : ℝ)/10^60) * quarticUniformFactor^6
abbrev quarticTripleEnvelope : PowerSeries ℝ := C ((324 : ℝ)/10^660) * quarticUniformFactor^3
abbrev quarticFourEnvelope : PowerSeries ℝ := C ((26244 : ℝ)/10^1260)

def slackFactoredQuarticDefect (s : Fin 4 → Fin 119 → ℤ) : PowerSeries ℝ :=
  X^4 * (C (slackConnectedFourthDefect s) * (quarticBaseline s)^2 -
    X^2 * (quarticPairTerm s 0 1 + quarticPairTerm s 0 2 + quarticPairTerm s 0 3 +
      quarticPairTerm s 1 2 + quarticPairTerm s 1 3 + quarticPairTerm s 2 3) -
    X^5 * (quarticTripleTerm s 0 1 2 + quarticTripleTerm s 0 1 3 +
      quarticTripleTerm s 0 2 3 + quarticTripleTerm s 1 2 3) - X^8 * quarticFourTerm s)

def slackQuarticDefectEnvelope : PowerSeries ℝ :=
  X^4 * (quarticConnectedEnvelope +
    X^2 * (quarticPairEnvelope + quarticPairEnvelope + quarticPairEnvelope +
      quarticPairEnvelope + quarticPairEnvelope + quarticPairEnvelope) +
    X^5 * (quarticTripleEnvelope + quarticTripleEnvelope +
      quarticTripleEnvelope + quarticTripleEnvelope) + X^8 * quarticFourEnvelope)

theorem quartic_connected_aggregate : AggregateMajorized quarticLabels
    (fun s ↦ C (slackConnectedFourthDefect s) * (quarticBaseline s)^2)
    quarticConnectedEnvelope := by
  intro n
  rw [coeff_C_mul]
  exact slack_connected_fourth_baseline_coefficient_mass n

theorem quartic_pair_aggregate (a b : Fin 4) (hab : a ≠ b) :
    AggregateMajorized quarticLabels (fun s ↦ quarticPairTerm s a b) quarticPairEnvelope := by
  intro n
  rw [coeff_C_mul]
  exact slack_omission_pair_coefficient_mass a b hab n

theorem quartic_triple_aggregate (a b c : Fin 4) (hab : a ≠ b) :
    AggregateMajorized quarticLabels (fun s ↦ quarticTripleTerm s a b c)
      quarticTripleEnvelope := by
  intro n
  rw [coeff_C_mul]
  exact slack_omission_three_coefficient_mass a b c hab n

theorem quartic_four_aggregate : AggregateMajorized quarticLabels quarticFourTerm
    quarticFourEnvelope := by
  intro n
  by_cases hn : n = 0
  · subst n
    simpa only [quarticFourTerm, quarticFourEnvelope, coeff_zero_C, abs_mul] using
      slack_omission_four_mass 0 1 2 3 (by decide)
  · simp [quarticFourTerm, quarticFourEnvelope, coeff_C, hn]

theorem slack_factored_quartic_defect_majorized : AggregateMajorized quarticLabels
    slackFactoredQuarticDefect slackQuarticDefectEnvelope := by
  have hp := (((((quartic_pair_aggregate 0 1 (by decide)).add
    (quartic_pair_aggregate 0 2 (by decide))).add
    (quartic_pair_aggregate 0 3 (by decide))).add
    (quartic_pair_aggregate 1 2 (by decide))).add
    (quartic_pair_aggregate 1 3 (by decide))).add
    (quartic_pair_aggregate 2 3 (by decide))
  have ht := (((quartic_triple_aggregate 0 1 2 (by decide)).add
    (quartic_triple_aggregate 0 1 3 (by decide))).add
    (quartic_triple_aggregate 0 2 3 (by decide))).add
    (quartic_triple_aggregate 1 2 3 (by decide))
  exact (((quartic_connected_aggregate.sub (hp.shift 2)).sub (ht.shift 5)).sub
    (quartic_four_aggregate.shift 8)).shift 4

set_option maxHeartbeats 2000000 in
/-- The bounded expression is exactly the corrected four-series product defect. -/
theorem slack_factored_quartic_defect_identity (s : Fin 4 → Fin 119 → ℤ) :
    let A := quarticFactor s
    let d := fun i ↦ C (slackOmittedDefect s i)
    let e := C (slackConnectedFourthDefect s)
    let p := fun i ↦ C (slackInputProbability (s i))
    let B := quarticBaseline s
    (B + X^3*(d 0+d 1+d 2+d 3) +
      X^4*(e+p 0*d 0+p 1*d 1+p 2*d 2+p 3*d 3))*B^2 -
      (A 1*A 2*A 3+d 0*X^3)*(A 0*A 2*A 3+d 1*X^3)*
      (A 0*A 1*A 3+d 2*X^3)*(A 0*A 1*A 2+d 3*X^3) =
      slackFactoredQuarticDefect s := by
  have h := QuarticProductDefect.product_defect (X : PowerSeries ℝ)
    (C (slackInputProbability (s 0))) (C (slackInputProbability (s 1)))
    (C (slackInputProbability (s 2))) (C (slackInputProbability (s 3)))
    (C (slackOmittedDefect s 0)) (C (slackOmittedDefect s 1))
    (C (slackOmittedDefect s 2)) (C (slackOmittedDefect s 3))
    (C (slackConnectedFourthDefect s))
  dsimp only at h ⊢
  have hB : quarticBaseline s = quarticFactor s 0 * quarticFactor s 1 *
      quarticFactor s 2 * quarticFactor s 3 := by
    simp only [quarticBaseline, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change quarticFactor s 0 * (quarticFactor s 1 *
      (quarticFactor s 2 * quarticFactor s 3)) = _
    ring
  convert h using 1
  all_goals
    try simp only [slackFactoredQuarticDefect, quarticPairTerm, quarticTripleTerm,
      quarticFourTerm]
    try simp only [hB, map_mul]
    try simp only [quarticFactor]
    try ring

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_factored_quartic_defect_majorized
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_factored_quartic_defect_identity
