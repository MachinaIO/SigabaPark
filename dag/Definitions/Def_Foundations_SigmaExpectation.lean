import Definitions.Def_Foundations_SigmaIDSimulation
/-! # Statistical Sigma proximity against bounded continuation scores
The positive part of the pointwise excess has mass at most the event distance.
This supplies the adaptive relay with the same error for every bounded test. -/
namespace Foundations.SigmaExpectation
open SigabaNeo Cslib SigmaProtocol
open scoped ENNReal
theorem weighted {α : Type} (μ ν : PMF α) (ε : ℝ≥0∞) (h : StatClose μ ν ε) :
    IDTranscriptError.Close μ ν ε := by
  classical
  let E := {a | ν a<μ a}
  let e := fun a => μ a-ν a
  have split (a : α) : E.indicator μ a=E.indicator ν a+e a := by
    by_cases ha : a∈E
    · simp only [Set.indicator_of_mem ha,e,add_tsub_cancel_of_le (le_of_lt (show ν a<μ a from ha))]
    · have v : μ a≤ν a := le_of_not_gt ha
      simp [Set.indicator_of_notMem ha,e,tsub_eq_zero_of_le v]
  have sum : μ.toOuterMeasure E=ν.toOuterMeasure E+∑' a,e a := by
    simp only [PMF.toOuterMeasure_apply,split,ENNReal.tsum_add]
  have b := (h E).1
  rw [sum] at b
  have mass : ∑' a,e a≤ε := (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ν E))).mp b
  intro f hf
  calc
    _ ≤ ∑' a,(ν a*f a+e a) := by
      apply ENNReal.tsum_le_tsum
      intro a
      calc
        μ a*f a≤(ν a+e a)*f a := by gcongr;exact le_add_tsub 
        _ = ν a*f a+e a*f a := add_mul .. 
        _ ≤ ν a*f a+e a := by gcongr;exact mul_le_of_le_one_right' (hf a)
    _ ≤ _ := by rw [ENNReal.tsum_add];gcongr
end Foundations.SigmaExpectation
