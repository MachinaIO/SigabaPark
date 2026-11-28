import Definitions.Def_LatticeAttack_Research_Wall1_QuadrupleAbsoluteRankError
import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthThreshold

set_option autoImplicit true

/-! Absolute candidate-quadruple rank error under the fixed slack family. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

def slackQuadrupleAbsoluteRankError : ℝ :=
  ∑ e ∈ distinctInputQuadruples (centeredBall 119 slackRadius),
    |AffineGraphMoments.rankWeight (fun i ↦ rawAffinePoint (e i).val) - 1/(3329 : ℝ)^1600|

theorem slackQuadrupleAbsoluteRankError_le_counts :
    slackQuadrupleAbsoluteRankError ≤
      ((rawRankQuadruples (centeredBall 119 slackRadius) 2).card : ℝ)/(3329 : ℝ)^1600 +
      (rawRankQuadruples (centeredBall 119 slackRadius) 3).card/(3329 : ℝ)^1600 +
      (rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 3).card/(3329 : ℝ)^1200 +
      (rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 2).card/(3329 : ℝ)^800 := by
  have h := AffineGraphMoments.sum_rankWeight_quadruple_abs_error
    (distinctInputQuadruples (centeredBall 119 slackRadius))
    (fun e i ↦ rawAffinePoint (e i).val)
    (raw_quadruple_inputs_ne _ (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1))
  have he (r : ℕ) : AffineGraphMoments.compatibleRankQuadruples
      (distinctInputQuadruples (centeredBall 119 slackRadius))
      (fun e i ↦ rawAffinePoint (e i).val) r =
      rawCompatibleRankQuadruples (centeredBall 119 slackRadius) r := by
    unfold AffineGraphMoments.compatibleRankQuadruples rawCompatibleRankQuadruples rawRankQuadruples
    rw [filter_filter]
  rw [he 3, he 2] at h
  exact h

theorem slack_compatible_rank_three_mass_le :
    ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 3).card : ℝ)/(3329:ℝ)^1200 ≤
      (1:ℝ)/10^27 + (1:ℝ)/10^36 := by
  have hc := compatible_rank_three_quadruples_card_split (centeredBall 119 slackRadius)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1)
  have hr : ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 3).card : ℝ) ≤
      4*(centeredBall 119 slackRadius).card*(compatibleRankTwoTriples
        (centeredBall 119 slackRadius)).card + (rawFourCircuits (centeredBall 119 slackRadius)).card := by
    exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 3329^1200)
  have he : (4*(centeredBall 119 slackRadius).card*(compatibleRankTwoTriples
      (centeredBall 119 slackRadius)).card + (rawFourCircuits (centeredBall 119 slackRadius)).card : ℝ) /
      (3329:ℝ)^1200 = 4*slackMean*slackCompatibleTripleTerm +
      (rawFourCircuits (centeredBall 119 slackRadius)).card/(3329:ℝ)^1200 := by
    unfold slackMean slackCompatibleTripleTerm
    have hp : (3329:ℝ)^1200 = (3329:ℝ)^400 * (3329:ℝ)^800 := by rw [← pow_add]
    rw [hp]
    field_simp
  rw [he] at hd
  have hcircuit := div_le_div_of_nonneg_right
    (raw_four_circuits_card_le (k := 119) slackRadius _ SlackFourthSectionNumeric.beta_pos)
    (by positivity : (0:ℝ) ≤ 3329^1200)
  have hn := hcircuit.trans fourth_gaussian_bound_le_numeric
  linarith [fourth_extension_errors.2]

set_option exponentiation.threshold 2048 in
theorem slackQuadrupleAbsoluteRankError_le_numeric :
    slackQuadrupleAbsoluteRankError ≤ (6 : ℝ)/10^27 := by
  have h := slackQuadrupleAbsoluteRankError_le_counts
  have h2 := fourth_rank_mass_le (r := 2) (by omega)
  have h3 := fourth_rank_mass_le (r := 3) (by omega)
  have hb2 := fourth_rank_two_le_numeric
  have hb3 := slack_compatible_rank_three_mass_le
  linarith

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackQuadrupleAbsoluteRankError_le_numeric
