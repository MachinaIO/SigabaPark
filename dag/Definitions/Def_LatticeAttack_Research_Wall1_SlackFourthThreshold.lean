import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthAnalyticBound
import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthSectionNumeric
import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthNumeric

set_option autoImplicit true

/-! Unconditional fourth factorial cumulant bound for the fixed actual slack family. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open CenteredPrefixOccupancy FiniteFourRelationBound

lemma fourth_gaussian_bound_le_numeric :
    ((3329:ℝ)^2 * Real.exp (4*SlackFourthSectionNumeric.beta*slackRadius^2) *
      (thetaProduct 3329 SlackFourthSectionNumeric.beta)^519) / (3329:ℝ)^1200 ≤
        (1:ℝ)/10^36 := by
  have hs : slackRadius^2 = 8415829 := Real.sq_sqrt (by norm_num)
  have he : Real.exp (4*SlackFourthSectionNumeric.beta*slackRadius^2) ≤ (68/25:ℝ)^779 := by
    apply (Real.exp_le_exp.mpr ?_).trans SlackFourthNumeric.exp_779_le
    rw [hs]
    norm_num [SlackFourthSectionNumeric.beta]
  have ht := SlackFourthSectionNumeric.thetaProduct_le
  have ht0 := thetaProduct_nonneg 3329 SlackFourthSectionNumeric.beta
  calc
    _ ≤ (3329:ℝ)^2*(68/25:ℝ)^779*25500000^519/3329^1200 := by gcongr
    _ ≤ _ := SlackFourthNumeric.realUpper_le

/-- No unproved circuit-count or independence premise remains in this fourth-order bound. -/
theorem actualFactorialCumulant_four_le_numeric :
    |actualFactorialCumulant 4| ≤ (3:ℝ)/10^26 := by
  have h := actualFactorialCumulant_four_le_theta SlackFourthSectionNumeric.beta_pos
  have hn := fourth_gaussian_bound_le_numeric
  linarith

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualFactorialCumulant_four_le_numeric
