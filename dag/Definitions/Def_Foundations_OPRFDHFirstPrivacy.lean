import Definitions.Def_Foundations_OPRFDHFinalHash
import CslibFrontier.Probability.Product

/-! # OPRF1 sender privacy with the identity included in the public random oracle
For a nonidentity hash response, the exponent blinder permutes the nonzero
exponents. The simulation samples a nonidentity group element independently of
the receiver's input. The exceptional identity occurs with probability 1/q.
The postprocessor can access the complete shared oracle and arbitrary private coins. -/
namespace Foundations.OPRFDHSenderView
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable {F X V : Type} [Field F] [Fintype F] [Fintype Fˣ] [Fintype X] [DecidableEq X]

noncomputable def firstReal (x : X) (respond : (X → F) → F → PMF V) :=
  (uniformOfFintype (X → F)).bind fun H =>
    (uniformOfFintype Fˣ).bind fun r => respond H (H x * (r:F))

noncomputable def firstSim (respond : (X → F) → F → PMF V) :=
  (uniformOfFintype (X → F)).bind fun H =>
    (uniformOfFintype Fˣ).bind fun r => respond H (r:F)

theorem first_privacy (x : X) (respond : (X → F) → F → PMF V) :
    CloseTo (firstReal x respond) (firstSim respond) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let μ := uniformOfFintype (X → F)
  have hid : μ.toOuterMeasure {H | H x=0} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
    change μ.toOuterMeasure ((fun H => H x) ⁻¹' {0})=_
    rw [← PMF.toOuterMeasure_map_apply]
    simp only [μ,← pi_uniformOfFintype,pi_map_eval,PMF.toOuterMeasure_apply_singleton,uniformOfFintype_apply]
  intro event
  rw [← hid]
  unfold firstReal firstSim
  let real := fun H : X → F => (uniformOfFintype Fˣ).bind fun r => respond H (H x*(r:F))
  let sim := fun H : X → F => (uniformOfFintype Fˣ).bind fun r => respond H (r:F)
  change (μ.bind real).toOuterMeasure event ≤ (μ.bind sim).toOuterMeasure event + _
  rw [PMF.toOuterMeasure_bind_apply μ real event,PMF.toOuterMeasure_bind_apply μ sim event,
    PMF.toOuterMeasure_apply μ {H | H x=0},← tsum_add]
  dsimp only [real,sim]
  apply tsum_le_tsum
  intro H
  by_cases zero : H x=0
  · simp only [Set.indicator_apply,Set.mem_setOf_eq,zero,ite_true,μ]
    apply le_add_of_le_right
    exact mul_le_of_le_one_right zero_le (toOuterMeasure_le_one _ _)
  · have eq : (uniformOfFintype Fˣ).bind (fun r => respond H (H x * (r:F))) =
        (uniformOfFintype Fˣ).bind (fun r => respond H (r:F)) :=
      uniformOfFintype_bind_equiv (Equiv.mulLeft (Units.mk0 (H x) zero)) (fun r => respond H (r:F))
    dsimp only
    erw [eq]; exact le_self_add

end Foundations.OPRFDHSenderView
