import Definitions.Def_Foundations_ThresholdGapRosterPrediction

/-! A guarantee on every fixed full-threshold coalition forces an
exponential number of advance guesses for any constant success probability. -/
namespace Foundations.ThresholdGapRosterWorstCase
open Cslib.Probability.PMF ThresholdGapRosterPrediction
open scoped ENNReal
noncomputable def against {n : ℕ} (predict : PMF (Finset (Roster n))) (z : Roster n) :=
  predict.map (fun s => decide (z∈s))

theorem necessary {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n)))
    (size : ∀ s∈predict.support,s.card≤Q) (p : ℝ≥0∞) (guarantee : ∀ z, p≤against predict z true) :
    p*((2^n-1:ℕ):ℝ≥0∞)≤Q := by
  classical
  let u := uniformOfFintype (Roster n)
  have eq : trial predict=u.bind (against predict) := by
    unfold trial against
    simp only [←PMF.bind_pure_comp]
    exact PMF.bind_comm .. 
  have hp : p≤trial predict true := by
    rw [eq,PMF.bind_apply]
    calc p = ∑' z,u z*p := by rw [ENNReal.tsum_mul_right,u.tsum_coe,one_mul]
         _ ≤ _ := ENNReal.tsum_le_tsum fun z => by gcongr;exact guarantee z
  have hn : 0<2^n-1 := by rw [← count];exact Fintype.card_pos
  calc p*((2^n-1:ℕ):ℝ≥0∞) ≤ (Q*((2^n-1:ℕ):ℝ≥0∞)⁻¹)*((2^n-1:ℕ):ℝ≥0∞) := by
          gcongr
          exact hp.trans (lower Q predict size)
       _ = _ := by rw [mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp),mul_one]

end Foundations.ThresholdGapRosterWorstCase
