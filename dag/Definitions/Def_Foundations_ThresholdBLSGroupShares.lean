import Definitions.Def_Foundations_ThresholdBLSBlockChoice
import Definitions.Def_Foundations_ThresholdBLSGroupReply

/-! Produce the grouped leak view for a runtime coalition, preserving the nested tuple of empty rows for each hidden owner. -/
namespace Foundations.ThresholdBLSGroupShares
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib ThresholdBLSSelection ThresholdBLSBlockChoice
variable {N : ℕ} (counts : Fin N → ℕ)
def emptyRows (n : ℕ) := encodeTuple (List.replicate n ([]:W))
def table (w : ℕ) := List.ofFn fun i : Fin N => (2*(counts i*(2*w+1))+1,MultiTapeTM.frame (emptyRows (counts i)))
noncomputable def machine (w : ℕ) := ThresholdBLSBlockChoice.machine (table counts w)

theorem frameList (xs : List W) : (xs.map MultiTapeTM.frame).flatten=encodeTuple xs := by
  induction xs <;> simp_all [encodeTuple_cons,encodeTuple_nil]

theorem run (w : ℕ) (sec : Row counts → W) (len : ∀ i,(sec i).length=w) (b : Fin N → Bool) :
    (machine counts w).run (encodeTuple [List.ofFn b,grouped counts sec])=
      PMF.pure (grouped counts (fun j => if b j.1 then sec j else [])) := by
  let packet := fun i : Fin N => encodeTuple (List.ofFn fun j : Fin (counts i) => sec ⟨i,j⟩)
  let rs := List.ofFn fun i : Fin N => Block.mk (b i) (MultiTapeTM.frame (packet i)) (MultiTapeTM.frame (emptyRows (counts i)))
  have size (i : Fin N) : (packet i).length=counts i*(2*w+1) := by
    have h := ThresholdBLSGroupTape.block_len w (List.ofFn (fun j : Fin (counts i) => sec ⟨i,j⟩))
      (by intro x hx;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx;exact len _)
    simpa [packet] using h
  have desc : rs.map spec=table counts w := by simp [table,rs,spec,List.map_ofFn,Function.comp_def,size]
  have bits : rs.map Block.bit=List.ofFn b := by simp [rs,List.map_ofFn,Function.comp_def]
  have live : (rs.map Block.live).flatten=grouped counts sec := by
    simpa [rs,List.map_ofFn,Function.comp_def,packet,grouped] using frameList (List.ofFn packet)
  have yes (i : Fin N) : choose (Block.mk (b i) (MultiTapeTM.frame (packet i)) (MultiTapeTM.frame (emptyRows (counts i))))=
      MultiTapeTM.frame (encodeTuple (List.ofFn (fun j : Fin (counts i) => if b i then sec ⟨i,j⟩ else []))) := by
    cases h : b i <;> simp [choose,packet,h,emptyRows]
  have out : (rs.map choose).flatten=grouped counts (fun j => if b j.1 then sec j else []) := by
    simp only [rs,List.map_ofFn,Function.comp_def,yes]
    simpa only [grouped,List.map_ofFn,Function.comp_def] using frameList (List.ofFn fun i : Fin N =>
      encodeTuple (List.ofFn (fun j : Fin (counts i) => if b i then sec ⟨i,j⟩ else [])))
  simpa only [machine,desc,bits,live,out] using ThresholdBLSBlockChoice.run rs

end Foundations.ThresholdBLSGroupShares
