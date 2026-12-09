import Definitions.Def_Foundations_IDTranscriptError
import CslibFrontier.Probability.IID
/-! # Statistical error of a finite public transcript bank
A bounded discrepancy in transcript expectations accumulates at most once
per draw, even for an arbitrary randomized continuation of the entire bank. -/
namespace Foundations.IDBankSamplingError
open SigabaNeo Cslib IDTranscriptError
open scoped ENNReal
theorem mix {X : Type} (D : PMF X) (f g : X → PMF Bool) (δ : ℝ≥0∞)
    (onKey : ∀ x∈D.support,f x true≤g x true+δ) :
    D.bind f true≤D.bind g true+δ := by
  rw [PMF.bind_apply,PMF.bind_apply,←Split.tsum_mul_add_const]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases h : x∈D.support
  · exact mul_le_mul_right (onKey x h) (D x)
  · rw [(PMF.apply_eq_zero_iff ..).mpr h];simp
theorem iid {X : Type} (μ ν : PMF X) (δ : ℝ≥0∞) (close : Close μ ν δ) (n : ℕ)
    (f : (Fin n → X) → PMF Bool) :
    (Probability.PMF.iid μ n).bind f true≤(Probability.PMF.iid ν n).bind f true+n*δ := by
  induction n with
  | zero => simp [Probability.PMF.iid]
  | succ n ih =>
    let left := fun x => (Probability.PMF.iid μ n).bind (fun v => f (Fin.cons x v))
    let right := fun x => (Probability.PMF.iid ν n).bind (fun v => f (Fin.cons x v))
    have first : μ.bind left true≤ν.bind left true+δ := by
      simp only [PMF.bind_apply];exact close _ (fun _ => PMF.coe_le_one _ _)
    have tail := mix ν left right (n*δ) (fun x _ => ih (fun v => f (Fin.cons x v)))
    simp only [Probability.PMF.iid,Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def,Nat.cast_succ,add_mul,one_mul]
    exact first.trans ((add_le_add_left tail δ).trans_eq (add_assoc ..))
end Foundations.IDBankSamplingError
