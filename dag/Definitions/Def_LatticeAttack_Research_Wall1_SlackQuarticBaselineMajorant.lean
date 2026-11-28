import Definitions.Def_LatticeAttack_Research_Wall1_BernoulliCoefficientMajorant
import Definitions.Def_LatticeAttack_Research_Wall1_SlackQuarticParameters
import Definitions.Def_LatticeAttack_Research_Wall1_TripleProbabilityBound

set_option autoImplicit true

/-! Coefficient bounds for the connected-fourth term times the squared baseline. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset PowerSeries RawPrefixOccupancy CenteredPrefixOccupancy CoefficientMajorant
open scoped Classical

theorem slack_four_baseline_squared_majorized (s : Fin 4 → Fin 119 → ℤ) :
    AbsMajorized ((∏ i : Fin 4, (1 + C (slackInputProbability (s i)) * X))^2)
      ((1 + C ((9 : ℝ)/10^300) * X)^8) := by
  apply bernoulli_four_squared
  intro i
  rw [abs_of_nonneg (slackInputProbability_nonneg _)]
  exact slack_inputHitProbability_le_numeric _

/-- This controls only the connected-fourth summand of the quartic product defect. -/
theorem slack_connected_fourth_baseline_coefficient_mass (n : ℕ) :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |coeff n (C (slackConnectedFourthDefect s) *
        (∏ i : Fin 4, (1 + C (slackInputProbability (s i)) * X))^2)| ≤
      ((7 : ℝ)/10^27) * coeff n ((1 + C ((9 : ℝ)/10^300) * X)^8) := by
  apply weighted_mass
  · intro s _
    exact slack_four_baseline_squared_majorized s
  · exact (slack_four_baseline_squared_majorized (fun _ _ ↦ 0)).nonneg
  · exact slack_connectedFourthDefect_mass_le_numeric

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_connected_fourth_baseline_coefficient_mass
