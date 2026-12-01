import Definitions.Def_Foundations_ThresholdBLSExtractTape
import Definitions.Def_Foundations_ThresholdBLSFraming

/-! A verifying aggregate containing the victim is converted by the clocked correction
machine into the victim's ordinary BLS signature. -/
namespace Foundations.ThresholdBLSExtractLaw
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSAccountable
variable (P : Certified.Params) {N : ℕ}

theorem masked (a : Fin N → F P) (J : Finset (Fin N)) :
    BitString.SubsetSum.hash a (fun j => decide (j∈J))=∑ j∈J,a j := by
  simp only [BitString.SubsetSum.hash,decide_eq_true_eq]
  rw [←Finset.sum_filter]
  simp

theorem extract (a : Fin N → F P) (v : Fin N) (J : Finset (Fin N)) (t : ℕ) (h : F P) (s : W)
    (ok : accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) h t J s) (included : v∈J) :
    (ThresholdBLSExtractTape.machine P N).M.run
      (ThresholdBLSExtractTape.input P (ThresholdBLSFraming.leak P v a) (fun j => decide (j∈J)) (encode P h) s)=
      PMF.pure (sign P (a v) h) := by
  obtain ⟨_,rfl⟩ := (checked P a h t J s).1 ok
  let rest := ThresholdBLSFraming.leak P v a
  have er : ∑ j∈J.erase v,rest j=∑ j∈J.erase v,a j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [rest,ThresholdBLSFraming.leak,(Finset.mem_erase.mp hj).1]
  have zero : rest v=0 := by simp [rest,ThresholdBLSFraming.leak]
  have decomposition := Finset.sum_erase_add J a included
  have del := Finset.sum_erase_add J rest included
  rw [zero,add_zero,er] at del
  have e := ThresholdBLSExtractTape.run P rest (fun j => decide (j∈J)) h (h*∑ j∈J,a j)
  refine e.trans (congrArg (fun x => PMF.pure (encode P x)) ?_)
  rw [masked,←del,←decomposition]
  ring

end Foundations.ThresholdBLSExtractLaw
