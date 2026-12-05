import Definitions.Def_Foundations_ThresholdBLSPackedRows

/-! Serialization of the live prefix of a capped vector into the source-selected owner groups. -/
namespace Foundations.ThresholdBLSRosterRender
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdBLSGroupReply
open ThresholdBLSRuntimeGroups ThresholdBLSLinear
variable {n R : ℕ} (counts : Fin n → ℕ)
def blocks (v : Row counts → W) := List.ofFn fun i => List.ofFn fun j => v ⟨i,j⟩
theorem encoded_append (a b : List W) : encodeTuple (a++b)=encodeTuple a++encodeTuple b := by
  induction a <;> simp [encodeTuple_nil,encodeTuple_cons,List.append_assoc, *]

theorem render (N w : ℕ) (hn : n≤N) (hr : (order counts).length≤R)
    (ys : Fin R → W) (v : Row counts → W) (hw : ∀ j,(ys j).length=w)
    (live : ∀ j : Fin (order counts).length,ys (Fin.castLE hr j)=v (row counts j)) :
    (ThresholdBLSRuntimeGroups.machine (2*w+1) N R).run (encodeTuple [
      schedule (List.ofFn counts),encodeTuple (List.ofFn ys)])=PMF.pure (ThresholdBLSSelection.grouped counts v) := by
  have hlen : (blocks counts v).map List.length=List.ofFn counts := by simp [blocks,List.map_ofFn,Function.comp_def]
  have whole : (encodeTuple (List.ofFn ys)).length=R*(2*w+1) := by
    simpa using ThresholdBLSGroupTape.block_len w (List.ofFn ys) (by
      intro x hx;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx;exact hw j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  let pad := encodeTuple (List.ofFn fun j : Fin k => ys (Fin.natAdd (order counts).length j))
  have eq : encodeTuple (List.ofFn ys)=((blocks counts v).map encodeTuple).flatten++pad := by
    rw [List.ofFn_add,encoded_append,blocks,←ThresholdBLSGroupReply.flat counts v]
    exact congrArg (fun f => encodeTuple (List.ofFn f)++pad) (funext live)
  have width (b) (hb : b∈blocks counts v) (x) (hx : x∈b) : (Turing.MultiTapeTM.frame x).length=2*w+1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have hm := ThresholdBLSGroupedKernel.member counts ⟨i,j⟩
    obtain ⟨l,hl,e⟩ := List.mem_iff_getElem.mp hm
    have e' := live ⟨l,hl⟩
    rw [show row counts ⟨l,hl⟩=⟨i,j⟩ from e] at e'
    simp [←e',hw]
  rw [eq,←hlen]
  simpa only [ThresholdBLSSelection.grouped,blocks,List.map_ofFn,Function.comp_def] using
    (ThresholdBLSRuntimeGroups.grouped (2*w+1) N _ (blocks counts v) pad width (by simpa [blocks])
      (by simpa [hlen,←length_order] using hr) (by rw [←eq,whole]))
end Foundations.ThresholdBLSRosterRender
