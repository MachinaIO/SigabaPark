import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthIdentity
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthMomentExact
import Definitions.Def_LatticeAttack_Research_Wall1_CandidateInputQuadruples
import Definitions.Def_LatticeAttack_Research_Wall1_SlackInputPowerBound

set_option autoImplicit true

/-! Exact fourth cumulant after cancellation of the independent moment terms. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy CandidateInputPairs FactorialMomentTransfer

/-- Fourth-order rank counts, with the third-order extension subtraction explicit. -/
theorem actualFactorialCumulant_four_counts :
    let T := centeredBall 119 slackRadius
    actualFactorialCumulant 4 =
      (-6 * (inputFourthSum T Prod.snd : ℝ) - (rawRankQuadruples T 2).card -
        (rawRankQuadruples T 3).card + 4 * T.card * (rankTwoTriples T).card) /
          (3329 : ℝ)^1600 +
      ((rawCompatibleRankQuadruples T 3).card -
        4 * (T.card : ℝ) * (compatibleRankTwoTriples T).card) / (3329 : ℝ)^1200 +
      (rawCompatibleRankQuadruples T 2).card / (3329 : ℝ)^800 := by
  dsimp only
  have hF := raw_fourth_factorial_exact (by decide : 119 ≤ 512)
    (centeredBall 119 slackRadius)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1)
  have hc := ordered_distinct_input_quadruples_card_real (centeredBall 119 slackRadius) Prod.snd
  change ((distinctInputQuadruples (centeredBall 119 slackRadius)).card : ℝ) = _ at hc
  rw [hc] at hF
  change factorialAverage slackCount 4 = _ at hF
  rw [actualFactorialCumulant_four_from_lower, hF, actualCorrection_two_exact,
    actualFactorialCumulant_three_counts]
  unfold slackMean slackInputSquareSum
  have h800 : (3329 : ℝ)^800 = ((3329 : ℝ)^400)^2 := by rw [← pow_mul]
  have h1200 : (3329 : ℝ)^1200 = ((3329 : ℝ)^400)^3 := by rw [← pow_mul]
  have h1600 : (3329 : ℝ)^1600 = ((3329 : ℝ)^400)^4 := by rw [← pow_mul]
  rw [h800, h1200, h1600]
  have hQ : (3329 : ℝ)^400 ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize (3329 : ℝ)^400 = Q at *
  field_simp
  ring

/-- The all-equal-input fourth-order term is already numerically negligible. -/
theorem fourth_diagonal_term_le_numeric :
    6 * (inputFourthSum (centeredBall 119 slackRadius) Prod.snd : ℝ) /
      (3329 : ℝ)^1600 ≤ (1 : ℝ)/10^893 := by
  have h := slack_inputPowerSum_le_numeric 3
  have he : inputPowerSum (centeredBall 119 slackRadius) Prod.snd (3+1) =
      inputFourthSum (centeredBall 119 slackRadius) Prod.snd := rfl
  rw [he] at h
  have hp : (3329 : ℝ)^1600 = ((3329 : ℝ)^400)^4 := by rw [← pow_mul]
  rw [hp, mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)).trans
  set_option exponentiation.threshold 2048 in norm_num

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualFactorialCumulant_four_counts
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.fourth_diagonal_term_le_numeric
