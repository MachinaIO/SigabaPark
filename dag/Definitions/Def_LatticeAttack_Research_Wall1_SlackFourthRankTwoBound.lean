import Definitions.Def_LatticeAttack_Research_Wall1_RawRankTwoQuadrupleBound
import Definitions.Def_LatticeAttack_Research_Wall1_SlackThirdThreshold

set_option autoImplicit true

/-! A numerical fourth-order bound for compatible rank-two quadruples. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy

/-- The fourth compatible rank-two mass is bounded by the already certified triple mass. -/
theorem fourth_rank_two_le_triple :
    ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 2).card : ℝ) /
      (3329:ℝ)^800 ≤ 3329 * slackCompatibleTripleTerm := by
  have h := compatible_rank_two_quadruples_card_le (centeredBall 119 slackRadius)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1)
    (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).2.1)
  have hr : ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 2).card : ℝ) ≤
      3329 * (compatibleRankTwoTriples (centeredBall 119 slackRadius)).card := by exact_mod_cast h
  unfold slackCompatibleTripleTerm
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hr
    (by positivity : (0:ℝ) ≤ 3329^800)

/-- An unconditional bound on this component, not on the full fourth cumulant. -/
theorem fourth_rank_two_le_numeric :
    ((rawCompatibleRankQuadruples (centeredBall 119 slackRadius) 2).card : ℝ) /
      (3329:ℝ)^800 ≤ (4:ℝ)/10^27 := by
  have ht : slackCompatibleTripleTerm ≤ (1:ℝ)/10^30 :=
    (slackCompatibleTripleTerm_le_chernoff _ SlackTripleSectionNumeric.beta_pos.le).trans
      slackTripleChernoffBound_le_numeric
  apply fourth_rank_two_le_triple.trans
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3329)).trans
  norm_num

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.fourth_rank_two_le_numeric
