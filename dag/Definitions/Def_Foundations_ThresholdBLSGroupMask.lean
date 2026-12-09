import Definitions.Def_Foundations_ThresholdBLSMaskChoice
import Definitions.Def_Foundations_ThresholdBLSGroupReply

/-! Expand each owner bit to all its span rows in the same order used by the signing processor. -/
namespace Foundations.ThresholdBLSGroupMask
open SigabaNeo Cslib ThresholdBLSSelection
variable {N : ℕ} (counts : Fin N → ℕ)
def entry (n : ℕ) : ThresholdBLSMaskChoice.Entry := (List.replicate n true,List.replicate n false)
noncomputable def machine := ThresholdBLSMaskChoice.machine ((List.ofFn counts).map entry)

theorem expanded {ι : Type} (is : List ι) (rows : ι → ℕ) (b : ι → Bool) :
    ThresholdBLSMaskChoice.select ((is.map rows).map entry) (is.map b)=
      (is.map (fun i => List.replicate (rows i) (b i))).flatten := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : b i <;> simpa [ThresholdBLSMaskChoice.select,entry,h] using congrArg (List.append (List.replicate (rows i) (b i))) ih

theorem run (b : Fin N → Bool) : (machine counts).run (List.ofFn b)=
    PMF.pure (List.ofFn fun i => b (ThresholdBLSGroupReply.row counts i).1) := by
  rw [machine,ThresholdBLSMaskChoice.law _ _ (by simp)]
  apply congrArg PMF.pure
  have e := expanded (List.finRange N) counts b
  simp only [←List.ofFn_eq_map] at e
  rw [e]
  have eq : (List.ofFn fun i => b (ThresholdBLSGroupReply.row counts i).1)=
      (ThresholdBLSGroupReply.order counts).map (fun j => b j.1) := by
    apply List.ext_getElem <;> simp [ThresholdBLSGroupReply.row]
  rw [eq,ThresholdBLSGroupReply.order,List.map_flatten,ThresholdBLSGroupReply.indices]
  simp [List.map_ofFn,Function.comp_def]

theorem cost : (machine counts).cost≤1000000000000000000*
    (N+((List.ofFn counts).map (fun n => n+n+8)).sum+12)^3 := by
  simpa [machine,ThresholdBLSMaskChoice.size,entry,List.map_map,Function.comp_def]
    using ThresholdBLSMaskChoice.cost ((List.ofFn counts).map entry)

end Foundations.ThresholdBLSGroupMask
