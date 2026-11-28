import Definitions.Def_LatticeAttack_Research_Wall1_SlackFourthCircuitTarget
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourCircuitCount

set_option autoImplicit true

/-! Unconditional analytic fourth-cumulant bound for the actual slack family. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy CenteredPrefixOccupancy FiniteFourRelationBound

/-- The four-circuit count premise is discharged; only an explicit one-variable bound remains. -/
theorem actualFactorialCumulant_four_le_theta {β : ℝ} (hβ : 0 < β) :
    |actualFactorialCumulant 4| ≤
      ((3329:ℝ)^2 * Real.exp (4*β*slackRadius^2) * (thetaProduct 3329 β)^519) /
        (3329:ℝ)^1200 + (2:ℝ)/10^26 := by
  have hc := raw_four_circuits_card_le (k := 119) slackRadius β hβ
  have hd := div_le_div_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 3329^1200)
  have h := actualFactorialCumulant_four_le_circuits
  linarith

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualFactorialCumulant_four_le_theta
