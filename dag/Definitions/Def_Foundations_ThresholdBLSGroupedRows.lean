import Definitions.Def_Foundations_ThresholdBLSGroupMask

/-! Assemble the actual ordered span-equation tape for a runtime owner coalition. Each selected owner contributes every one of its rows. -/
namespace Foundations.ThresholdBLSGroupedRows
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib ThresholdBLSSelection ThresholdBLSGroupReply
variable {N : ℕ} (counts : Fin N → ℕ)
abbrev W := List Bool
def table (enc : Row counts → W) := (order counts).map fun j => (MultiTapeTM.frame (enc j),([]:W))
noncomputable def machine (enc : Row counts → W) :=
  (ThresholdBLSGroupMask.machine counts).andThenLin (ThresholdBLSMaskChoice.machine (table counts enc))
theorem selected {ι : Type} (is : List ι) (enc : ι → W) (b : ι → Bool) :
    ThresholdBLSMaskChoice.select (is.map (fun i => (MultiTapeTM.frame (enc i),([]:W)))) (is.map b)=
      encodeTuple ((is.filter b).map enc) := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : b i <;> simp [ThresholdBLSMaskChoice.select,h,ih,encodeTuple_cons]

theorem run (enc : Row counts → W) (b : Fin N → Bool) :
    (machine counts enc).run (List.ofFn b)=
      PMF.pure (encodeTuple (((order counts).filter (fun i => b i.1)).map enc)) := by
  have bits : (List.ofFn fun i => b (row counts i).1)=(order counts).map (fun j => b j.1) := by
    apply List.ext_getElem <;> simp [row]
  rw [machine,Machine.run_andThenLin,ThresholdBLSGroupMask.run,PMF.pure_bind,bits,
    ThresholdBLSMaskChoice.law _ _ (by simp [table])]
  exact congrArg PMF.pure (selected (order counts) enc (fun j => b j.1))

theorem cost (enc : Row counts → W) :
    (machine counts enc).cost≤500000*(1000000000000000000*
      (N+((List.ofFn counts).map (fun n => n+n+8)).sum+12)^3)*
      (1000000000000000000*((order counts).length+((order counts).map (fun j => 2*(enc j).length+1+8)).sum+12)^3) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ (ThresholdBLSGroupMask.cost counts)
  · simpa [table,ThresholdBLSMaskChoice.size,List.map_map,Function.comp_def] using ThresholdBLSMaskChoice.cost (table counts enc)

end Foundations.ThresholdBLSGroupedRows
