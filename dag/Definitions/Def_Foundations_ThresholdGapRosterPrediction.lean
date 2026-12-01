import Definitions.Def_Foundations_ThresholdGapRosterBarrier

/-! A randomized roster predictor may precommit to several candidates. A
fresh uniform proper coalition hits its list with probability at most the
list length divided by the exact number of full-threshold coalitions. -/
namespace Foundations.ThresholdGapRosterPrediction
open Cslib.Probability.PMF
open scoped ENNReal
abbrev Roster (n : ℕ) := {s : Finset (Fin n) // s≠Finset.univ}
instance {n : ℕ} [NeZero n] : Nonempty (Roster n) := ⟨⟨∅,by intro he;have h := congrArg Finset.card he;simp at h;exact NeZero.ne n h.symm⟩⟩

theorem count (n : ℕ) : Fintype.card (Roster n)=2^n-1 := by
  classical
  simp [Roster,Fintype.card_subtype_compl]

noncomputable def trial {n : ℕ} [NeZero n] (predict : PMF (Finset (Roster n))) :=
  predict.bind fun guesses => (uniformOfFintype (Roster n)).map (fun actual => decide (actual∈guesses))

theorem hit {n : ℕ} [NeZero n] (guesses : Finset (Roster n)) :
    ((uniformOfFintype (Roster n)).map (fun z => decide (z∈guesses))) true =
      guesses.card*((2^n-1:ℕ):ℝ≥0∞)⁻¹ := by
  classical
  simp only [PMF.map_apply,tsum_fintype,decide_eq_true_eq,uniformOfFintype_apply,count]
  simp [←Finset.sum_filter]

theorem lower {n : ℕ} [NeZero n] (Q : ℕ) (predict : PMF (Finset (Roster n))) (size : ∀ s∈predict.support,s.card≤Q) :
    trial predict true ≤ Q*((2^n-1:ℕ):ℝ≥0∞)⁻¹ := by
  classical
  rw [trial,PMF.bind_apply]
  calc _ ≤ ∑' s,predict s*(Q*((2^n-1:ℕ):ℝ≥0∞)⁻¹) := by
          apply ENNReal.tsum_le_tsum;intro s
          by_cases hs : s∈predict.support
          · rw [hit];gcongr;exact_mod_cast size s hs
          · simp [(predict.apply_eq_zero_iff s).mpr hs]
       _ = _ := by rw [ENNReal.tsum_mul_right,predict.tsum_coe,one_mul]

end Foundations.ThresholdGapRosterPrediction
