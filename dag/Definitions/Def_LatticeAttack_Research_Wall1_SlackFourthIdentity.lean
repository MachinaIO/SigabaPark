import Definitions.Def_LatticeAttack_Research_Wall1_FourthFactorialCumulant
import Definitions.Def_LatticeAttack_Research_Wall1_SlackThirdCounts

set_option autoImplicit true

/-! Fourth-order cancellations for the actual fixed-family count. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open RawPrefixOccupancy FactorialMomentTransfer

theorem actualFactorialCumulant_four :
    actualFactorialCumulant 4 = factorialAverage slackCount 4 -
      4*slackMean*factorialAverage slackCount 3 - 3*(factorialAverage slackCount 2)^2 +
      12*slackMean^2*factorialAverage slackCount 2 - 6*slackMean^4 := by
  have h := factorialCumulant_four (factorialAverage slackCount) (factorialAverage_zero _)
  simpa only [slack_first_factorial_average, actualFactorialCumulant] using h

/-- Isolate the fourth raw moment while preserving the lower-order cancellation exactly. -/
theorem actualFactorialCumulant_four_from_lower :
    actualFactorialCumulant 4 = factorialAverage slackCount 4 - slackMean^4 -
      12*slackMean^2*actualCorrection 2 - 12*(actualCorrection 2)^2 -
      4*slackMean*actualFactorialCumulant 3 := by
  rw [actualFactorialCumulant_four, actualFactorialCumulant_three_from_second,
    actualCorrection_two]
  ring

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.actualFactorialCumulant_four_from_lower
