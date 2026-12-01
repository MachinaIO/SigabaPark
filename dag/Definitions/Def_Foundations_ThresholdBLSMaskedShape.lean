import Definitions.Def_Foundations_ThresholdBLSDenseFilter
import Definitions.Def_Foundations_ThresholdBLSPadMask

/-! Correctness of the runtime owner-mask and padded matrix pair used by
the fixed-dimension grouped kernel machine. -/
namespace Foundations.ThresholdBLSMaskedShape
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupReply ThresholdBLSGroupedKernel ThresholdBLSRectangularKernel ThresholdBLSShapePacket
variable {q D R N n d : ℕ} [Fact q.Prime]
variable (c : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (c n d) → Linear q d)
def rows (n d : ℕ) (J : Finset (Fin n)) := (order (c n d)).map fun i => !(decide (i.1∈J))
def mask (n d R : ℕ) (J : Finset (Fin n)) (i : Fin R) := (rows c n d J)[i.val]?.getD false
theorem expanded (J : Finset (Fin n)) (hn : n≤N) (hr : (List.ofFn (c n d)).sum≤R) :
    (ThresholdBLSOwnerMask.machine N R).run (encodeTuple [ThresholdBLSRuntimeGroups.schedule (List.ofFn (c n d)),
      List.ofFn (fun i => decide (i∈J))])=PMF.pure (rows c n d J) := by
  let data := List.ofFn (fun i => (c n d i,decide (i∈J)))
  have h := ThresholdBLSOwnerMask.runMask N R data (by simpa [data] using hn) (by simpa [data,List.map_ofFn,Function.comp_def] using hr)
  have e : (data.flatMap fun p => List.replicate p.1 (!p.2))=rows c n d J := by
    simp [data,rows,order,indices,List.map_flatten,List.map_ofFn,Function.comp_def,List.flatMap_def,List.ofFn_const]
    congr 1; apply congrArg List.ofFn; funext i; exact (List.ofFn_const ..).symm
  simpa only [e,data,List.map_ofFn,Function.comp_def] using h

theorem masked (J : Finset (Fin n)) (i : Fin R) :
    (if mask c n d R J i then ThresholdBLSDenseFilter.zeroRow else matrix c M n d D R i)=
      rowAt D (ThresholdBLSPackedKernel.rows (c n d) (M n d) J) i := by
  by_cases hi : i.val<(order (c n d)).length
  · let j := (order (c n d))[i.val]
    by_cases h : j.1∈J <;> simp [j] at h <;>
      simp [mask,rows,matrix,rowAt,ThresholdBLSPackedKernel.rows,List.getElem?_map,List.getElem?_eq_getElem hi,
        h,padded,ThresholdBLSPackedKernel.zeroEq,ThresholdBLSDenseFilter.zeroRow,extend,Pi.zero_def]
    all_goals funext k; simp [extend]
  · have no := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    simp [mask,rows,matrix,rowAt,ThresholdBLSPackedKernel.rows,List.getElem?_map,no,ThresholdBLSDenseFilter.zeroRow]
theorem solve (J : Finset (Fin n)) (deny : ¬ThresholdSpanSharing.accepts (M n d) (ThresholdBLSSpan.rows Sigma.fst J))
    (hd : d≤D) (hr : (List.ofFn (c n d)).sum≤R) :
    ∃ u : Fin D → ZMod q,((ThresholdBLSDenseFilter.machine q D R).run (encodeTuple [
      ThresholdBLSPadMask.padded R (rows c n d J),ThresholdBLSKernelLayout.dense (CurveField.W q) (matrix c M n d D R)])).map
        (ThresholdSpanCompleteSolver.decode q D)=PMF.pure (some u) ∧
      ∀ i : Row (c n d),i.1∈J → M n d i (1,restrict hd u)=0 := by
  obtain ⟨u,run,h⟩ := solved (c n d) (M n d) J deny hd hr
  refine ⟨u,?_,h⟩
  have e := ThresholdBLSDenseFilter.solve (matrix c M n d D R) (mask c n d R J)
  simp only [masked] at e
  exact e.trans ((ThresholdSpanCompleteSolver.run (rowAt D (ThresholdBLSPackedKernel.rows (c n d) (M n d) J) (R:=R))).symm.trans run)
theorem canonical (J : Finset (Fin n)) (deny : ¬ThresholdSpanSharing.accepts (M n d) (ThresholdBLSSpan.rows Sigma.fst J))
    (hd : d≤D) (hr : (List.ofFn (c n d)).sum≤R) :
    ∃ u : Fin D → ZMod q,(ThresholdBLSDenseFilter.machine q D R).run (encodeTuple [
      ThresholdBLSPadMask.padded R (rows c n d J),ThresholdBLSKernelLayout.dense (CurveField.W q) (matrix c M n d D R)])=
        PMF.pure (ThresholdSpanSolverStep.output true u) ∧
      ∀ i : Row (c n d),i.1∈J → M n d i (1,restrict hd u)=0 := by
  obtain ⟨u,good,hidden⟩ := solve c M J deny hd hr
  let rs := rowAt D (ThresholdBLSPackedKernel.rows (c n d) (M n d) J) (R:=R)
  have wire := ThresholdBLSDenseFilter.launch (matrix c M n d D R) (mask c n d R J)
  simp only [masked] at wire
  obtain ⟨ok,v,h,agree⟩ := ThresholdSpanCompleteSolver.law rs
  have raw := wire.trans h
  change (((ThresholdBLSDenseFilter.machine q D R).run (encodeTuple [
    List.ofFn (mask c n d R J),ThresholdBLSKernelLayout.dense (CurveField.W q) (matrix c M n d D R)])).map _)=_ at good
  rw [raw,PMF.pure_map] at good
  have mem : some u∈(PMF.pure (some u)).support := by simp
  rw [←good,PMF.support_pure,Set.mem_singleton_iff] at mem
  have sz : q≤2^(CurveField.W q) := by
    have h := Nat.lt_size_self q
    change q≤2^(q.size+1)
    rw [pow_succ];omega
  have dec : decodeTuple 2 (ThresholdSpanSolverStep.output ok v)=[[ok],PrimeShamirTapeSchemes.pack (CurveField.W q) v] :=
    decodeTuple_encodeTuple [_,_]
  cases ok <;> simp [ThresholdSpanCompleteSolver.decode,dec,PrimeShamirTapeSchemes.unpack_pack sz] at mem
  subst u
  exact ⟨v,raw,hidden⟩
end Foundations.ThresholdBLSMaskedShape
