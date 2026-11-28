import Definitions.Def_LatticeAttack_Research_Wall1_WeightedTripleExtensionMass
import Definitions.Def_LatticeAttack_Research_Wall1_TripleDefectProductMass
import Definitions.Def_LatticeAttack_Research_Wall1_SlackQuarticBaselineMajorant

set_option autoImplicit true

/-! Omitted-triple product bounds directly on the actual quadruple input labels. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset PowerSeries RawPrefixOccupancy CenteredPrefixOccupancy
open TripleDefectProductMass CoefficientMajorant
open scoped Classical

lemma slack_omission_mem (s : Fin 4 → Fin 119 → ℤ)
    (hs : s ∈ quadrupleInputLabels (centeredBall 119 slackRadius)) (a : Fin 4) :
    s ∘ a.succAbove ∈ tripleInputLabels (centeredBall 119 slackRadius) := by
  obtain ⟨hi, hm⟩ := quadrupleInputLabels_properties _ _ hs
  exact (mem_tripleInputLabels_iff _ _).mpr
    ⟨hi.comp Fin.succAbove_right_injective, fun i ↦ hm _⟩

theorem slack_omission_pair_mass (a b : Fin 4) (hab : a ≠ b) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |slackOmittedDefect s a| * |slackOmittedDefect s b| ≤ (4 : ℝ)/10^60 := by
  let w := fun t : Fin 3 → Fin 119 → ℤ ↦ |slackTripleDefect (t 0) (t 1) (t 2)|
  have h := sum_product_le_square
    (quadrupleInputLabels (centeredBall 119 slackRadius))
    (tripleInputLabels (centeredBall 119 slackRadius))
    (fun s ↦ s ∘ a.succAbove) (fun s ↦ s ∘ b.succAbove) w
    (fun _ ↦ abs_nonneg _) (fun s hs ↦ slack_omission_mem s hs a)
    (fun s hs ↦ slack_omission_mem s hs b) (omitted_pair_injective a b hab).injOn
  apply h.trans
  have h0 : 0 ≤ ∑ t ∈ tripleInputLabels (centeredBall 119 slackRadius), w t :=
    sum_nonneg (fun _ _ ↦ abs_nonneg _)
  exact (pow_le_pow_left₀ h0 slack_triple_defect_mass_le_numeric 2).trans (by norm_num)

/-- The six Bernoulli factors accompanying each pair of omitted defects. -/
theorem slack_omission_pair_weight_majorized (s : Fin 4 → Fin 119 → ℤ) (a b : Fin 4) :
    AbsMajorized ((∏ i : Fin 4, (1 + C (slackInputProbability (s i)) * X)) *
      (1 + C (slackInputProbability (s a)) * X) *
      (1 + C (slackInputProbability (s b)) * X))
      ((1 + C ((9 : ℝ)/10^300) * X)^6) := by
  have hp (i : Fin 4) : |slackInputProbability (s i)| ≤ (9 : ℝ)/10^300 := by
    rw [abs_of_nonneg (slackInputProbability_nonneg _)]
    exact slack_inputHitProbability_le_numeric _
  have h := ((bernoulli_product univ (fun i ↦ slackInputProbability (s i)) _
    (fun i _ ↦ hp i)).mul (bernoulli _ _ (hp a))).mul (bernoulli _ _ (hp b))
  simpa only [card_univ, Fintype.card_fin, ← pow_succ] using h

theorem slack_omission_pair_coefficient_mass (a b : Fin 4) (hab : a ≠ b) (n : ℕ) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |coeff n (C (slackOmittedDefect s a * slackOmittedDefect s b) *
        ((∏ i : Fin 4, (1 + C (slackInputProbability (s i)) * X)) *
          (1 + C (slackInputProbability (s a)) * X) *
          (1 + C (slackInputProbability (s b)) * X)))| ≤
      ((4 : ℝ)/10^60) * coeff n ((1 + C ((9 : ℝ)/10^300) * X)^6) := by
  apply weighted_mass
  · intro s _
    exact slack_omission_pair_weight_majorized s a b
  · exact (slack_omission_pair_weight_majorized (fun _ _ ↦ 0) a b).nonneg
  · simpa only [abs_mul] using slack_omission_pair_mass a b hab

theorem slack_omission_abs_le (s : Fin 4 → Fin 119 → ℤ)
    (hs : s ∈ quadrupleInputLabels (centeredBall 119 slackRadius)) (a : Fin 4) :
    |slackOmittedDefect s a| ≤ ((9 : ℝ)/10^300)^2 := by
  have hm := slack_omission_mem s hs a
  have hi := tripleInputLabels_injective _ _ hm
  have hc := tripleInputLabels_centered _
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1) _ hm
  exact slackTripleDefect_abs_le_numeric _ _ _ (hc 0) (hc 1) (hi.ne (by decide))

set_option exponentiation.threshold 4096 in
theorem slack_omission_three_mass (a b c : Fin 4) (hab : a ≠ b) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |slackOmittedDefect s a| * |slackOmittedDefect s b| *
        |slackOmittedDefect s c| ≤ (324 : ℝ)/10^660 := by
  calc
    _ ≤ ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
        (|slackOmittedDefect s a| * |slackOmittedDefect s b|) *
          ((9 : ℝ)/10^300)^2 := by
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (slack_omission_abs_le s hs c)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
        |slackOmittedDefect s a| * |slackOmittedDefect s b|) *
          ((9 : ℝ)/10^300)^2 := (sum_mul ..).symm
    _ ≤ ((4 : ℝ)/10^60) * ((9 : ℝ)/10^300)^2 :=
      mul_le_mul_of_nonneg_right (slack_omission_pair_mass a b hab) (sq_nonneg _)
    _ = _ := by norm_num

set_option exponentiation.threshold 4096 in
theorem slack_omission_four_mass (a b c d : Fin 4) (hab : a ≠ b) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |slackOmittedDefect s a| * |slackOmittedDefect s b| *
        |slackOmittedDefect s c| * |slackOmittedDefect s d| ≤ (26244 : ℝ)/10^1260 := by
  calc
    _ ≤ ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
        (|slackOmittedDefect s a| * |slackOmittedDefect s b| *
          |slackOmittedDefect s c|) * ((9 : ℝ)/10^300)^2 := by
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (slack_omission_abs_le s hs d)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    _ = (∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
        |slackOmittedDefect s a| * |slackOmittedDefect s b| *
          |slackOmittedDefect s c|) * ((9 : ℝ)/10^300)^2 := (sum_mul ..).symm
    _ ≤ ((324 : ℝ)/10^660) * ((9 : ℝ)/10^300)^2 :=
      mul_le_mul_of_nonneg_right (slack_omission_three_mass a b c hab) (sq_nonneg _)
    _ = _ := by norm_num

theorem slack_omission_three_weight_majorized
    (s : Fin 4 → Fin 119 → ℤ) (a b c : Fin 4) :
    AbsMajorized ((1 + C (slackInputProbability (s a)) * X) *
      (1 + C (slackInputProbability (s b)) * X) *
      (1 + C (slackInputProbability (s c)) * X))
      ((1 + C ((9 : ℝ)/10^300) * X)^3) := by
  have hp (i : Fin 4) : |slackInputProbability (s i)| ≤ (9 : ℝ)/10^300 := by
    rw [abs_of_nonneg (slackInputProbability_nonneg _)]
    exact slack_inputHitProbability_le_numeric _
  have h := ((bernoulli _ _ (hp a)).mul (bernoulli _ _ (hp b))).mul
    (bernoulli _ _ (hp c))
  let A : PowerSeries ℝ := 1 + C ((9 : ℝ)/10^300) * X
  change AbsMajorized _ (A^3)
  rw [show A^3 = A*A*A by ring]
  exact h

theorem slack_omission_three_coefficient_mass
    (a b c : Fin 4) (hab : a ≠ b) (n : ℕ) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |coeff n (C (slackOmittedDefect s a * slackOmittedDefect s b *
        slackOmittedDefect s c) *
        ((1 + C (slackInputProbability (s a)) * X) *
          (1 + C (slackInputProbability (s b)) * X) *
          (1 + C (slackInputProbability (s c)) * X)))| ≤
      ((324 : ℝ)/10^660) * coeff n ((1 + C ((9 : ℝ)/10^300) * X)^3) := by
  apply weighted_mass
  · intro s _
    exact slack_omission_three_weight_majorized s a b c
  · exact (slack_omission_three_weight_majorized (fun _ _ ↦ 0) a b c).nonneg
  · simpa only [abs_mul] using slack_omission_three_mass a b c hab

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_omission_pair_coefficient_mass
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_omission_four_mass
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_omission_three_coefficient_mass
