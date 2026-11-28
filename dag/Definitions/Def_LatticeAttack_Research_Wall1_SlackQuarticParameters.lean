import Definitions.Def_LatticeAttack_Research_Wall1_WeightedTripleExtensionMass
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourHitPolynomial

set_option autoImplicit true

/-! Identify the aggregate-certified slack parameters with the four-event polynomial parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset PowerSeries RawPrefixOccupancy CenteredPrefixOccupancy
open ControlledPlane TerminalProjection FourHitSeries TripleHitSeries
open scoped Classical

def slackHitEvent (s : Fin 119 → ℤ) (p : Sample × Column) : Prop :=
  inputHit (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) p.1 p.2 s

lemma slackTripleDefect_eq_event (a b c : Fin 119 → ℤ) :
    slackTripleDefect a b c = tripleEventDefect (slackHitEvent a) (slackHitEvent b)
      (slackHitEvent c) := by rfl

lemma slackInputProbability_eq_event (s : Fin 119 → ℤ) :
    slackInputProbability s = eventProbability (slackHitEvent s) := by rfl

theorem slackConnectedFourthDefect_eq_event (s : Fin 4 → Fin 119 → ℤ) :
    slackConnectedFourthDefect s = connectedFourthDefect
      (slackHitEvent (s 0)) (slackHitEvent (s 1))
      (slackHitEvent (s 2)) (slackHitEvent (s 3)) := by
  unfold slackConnectedFourthDefect quadrupleJointDefect connectedFourthDefect
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero,
    Fin.prod_univ_zero, add_zero, mul_one]
  have h0 : slackOmittedDefect s 0 = tripleEventDefect
      (slackHitEvent (s 1)) (slackHitEvent (s 2)) (slackHitEvent (s 3)) := by rfl
  have h1 : slackOmittedDefect s 1 = tripleEventDefect
      (slackHitEvent (s 0)) (slackHitEvent (s 2)) (slackHitEvent (s 3)) := by rfl
  have h2 : slackOmittedDefect s 2 = tripleEventDefect
      (slackHitEvent (s 0)) (slackHitEvent (s 1)) (slackHitEvent (s 3)) := by rfl
  have h3 : slackOmittedDefect s 3 = tripleEventDefect
      (slackHitEvent (s 0)) (slackHitEvent (s 1)) (slackHitEvent (s 2)) := by rfl
  have hj : AffineGraphMoments.average (fun p : Sample × Column ↦
      if ∀ i, inputHit (by decide : 119 ≤ 512) (centeredBall 119 slackRadius) p.1 p.2 (s i)
      then (1 : ℝ) else 0) = eventProbability (fun p ↦
        slackHitEvent (s 0) p ∧ slackHitEvent (s 1) p ∧
        slackHitEvent (s 2) p ∧ slackHitEvent (s 3) p) := by
    unfold eventProbability
    apply congrArg AffineGraphMoments.average
    funext p
    simp [Fin.forall_fin_succ, slackHitEvent]
  rw [hj]
  change _ - _ - (slackInputProbability (s 0)*slackOmittedDefect s 0 +
    (slackInputProbability (s 1)*slackOmittedDefect s 1 +
    (slackInputProbability (s 2)*slackOmittedDefect s 2 +
     slackInputProbability (s 3)*slackOmittedDefect s 3))) = _
  rw [h0,h1,h2,h3]
  simp only [← slackInputProbability_eq_event]
  change _ - (slackInputProbability (s 0)*(slackInputProbability (s 1)*
    (slackInputProbability (s 2)*slackInputProbability (s 3)))) - _ = _
  ring

/-- The actual generating series in precisely the parameters with certified aggregate masses. -/
theorem slack_four_series_eq_certified_parameters (s : Fin 4 → Fin 119 → ℤ)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664) (hi : Function.Injective s) :
    inputHitSeries (by decide : 119 ≤ 512) (centeredBall 119 slackRadius)
      {s 0,s 1,s 2,s 3} =
      (1+C (slackInputProbability (s 0))*X)*(1+C (slackInputProbability (s 1))*X)*
      (1+C (slackInputProbability (s 2))*X)*(1+C (slackInputProbability (s 3))*X) +
      C (slackOmittedDefect s 0 + slackOmittedDefect s 1 +
         slackOmittedDefect s 2 + slackOmittedDefect s 3)*X^3 +
      C (slackConnectedFourthDefect s +
        slackInputProbability (s 0)*slackOmittedDefect s 0 +
        slackInputProbability (s 1)*slackOmittedDefect s 1 +
        slackInputProbability (s 2)*slackOmittedDefect s 2 +
        slackInputProbability (s 3)*slackOmittedDefect s 3)*X^4 := by
  have h := inputHitSeries_four_eq_corrected (by decide : 119 ≤ 512)
    (centeredBall 119 slackRadius) s hc hi
  simp only [slackInputProbability_eq_event, slackConnectedFourthDefect_eq_event,
    slackOmittedDefect, slackTripleDefect_eq_event]
  exact h

theorem slack_event_connectedFourthDefect_mass_le_numeric :
    ∑ s ∈ quadrupleInputLabels (centeredBall 119 slackRadius),
      |connectedFourthDefect (slackHitEvent (s 0)) (slackHitEvent (s 1))
        (slackHitEvent (s 2)) (slackHitEvent (s 3))| ≤ (7 : ℝ)/10^27 := by
  simp_rw [← slackConnectedFourthDefect_eq_event]
  exact slack_connectedFourthDefect_mass_le_numeric

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackConnectedFourthDefect_eq_event

#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_four_series_eq_certified_parameters
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slack_event_connectedFourthDefect_mass_le_numeric
