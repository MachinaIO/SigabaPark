import Definitions.Def_LatticeAttack_Research_Wall1_RawRankDeficientCount
import Definitions.Def_LatticeAttack_Research_Wall1_CenteredInputReduction
import Definitions.Def_LatticeAttack_Research_Wall1_SlackSecondThreshold

set_option autoImplicit true

/-! Unconditional rank-deficiency counting errors for the fixed slack family. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy RawBallRounding

def slackRankDeficientMass (h : ℕ) : ℝ :=
  (rawRankDeficientTuples (centeredBall 119 slackRadius) h).card /
    ((3329 : ℝ)^400)^h

theorem slackRankDeficientMass_le_fiber (n : ℕ) :
    slackRankDeficientMass (n+1) ≤
      (n+1) * (3329:ℝ)^(n+1) * slackFiberUpper * slackMean^n := by
  have h := raw_rank_deficient_card_le (centeredBall 119 slackRadius) n
    (2 * Real.sqrt (slackRadius^2 + 400/4)^400 * unitVolume 400)
    (centeredBall_reduced_inputFiber_upper 119 slackRadius)
  unfold slackRankDeficientMass slackFiberUpper slackMean
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ (3329^400)^(n+1))).trans_eq
  rw [div_pow, pow_succ]
  ring

theorem slackRankDeficientMass_le_numeric (n : ℕ) :
    slackRankDeficientMass (n+1) ≤
      (n+1) * (3329:ℝ)^(n+1) * ((9:ℝ)/10^300) * (119:ℝ)^n := by
  have hm := slackMean_le_upper.trans slackMeanUpper_le_119
  have hmp := pow_le_pow_left₀ (by unfold slackMean; positivity) hm n
  have hr := slackFiberUpper_le_numeric
  apply (slackRankDeficientMass_le_fiber n).trans
  gcongr
  unfold slackMean
  positivity

theorem slackRankDeficientMass_four_le : slackRankDeficientMass 4 ≤ (1:ℝ)/10^278 := by
  apply (slackRankDeficientMass_le_numeric 3).trans
  set_option exponentiation.threshold 1024 in norm_num

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackRankDeficientMass_four_le
