import Definitions.Def_Foundations_ROMKDFSingle

/-! # Operational interface for the KDF guessing reduction
An oracle-free list machine realizing the semantic query recorder inherits the full
distinguishing advantage in the original guessing experiment. A machine realizing a fixed
list position has the corresponding singleton success. These transfer lemmas isolate exactly
the two machine laws required of the wrapper compiler. -/
namespace Foundations.ROMKDF
open SigabaNeo ROM ROMHashImpl

def Records (h : ROM.Params) (A : Machine 1) (B : Machine) :=
  ∀ leak : Word, B.run (encodeTuple [paramsWord h,leak]) = (simulatedList h A leak).map encodeTuple

def Selects (h : ROM.Params) (A : Machine 1) (j : ℕ) (B : Machine) :=
  ∀ leak : Word, B.run (encodeTuple [paramsWord h,leak]) =
    (simulatedList h A leak).map (fun l => l.getD j [])

noncomputable def guess (h : ROM.Params) (d : Source) (B : Machine) :=
  prob (d.bind fun r => (B.run (encodeTuple [paramsWord h,r.2])).map fun w => (r.1,w))
    fun r => r.1 = r.2

theorem list_machine (h : ROM.Params) (d : Source) (A : Machine 1) (B : Machine) (Q : ℕ)
    (cap : Budget h A Q) (law : Records h A B) : listGuess h d Q B = listSuccess h A d := by
  let f := fun t : Word × List Word => (t.1,encodeTuple t.2)
  have eq : (d.bind fun r => (B.run (encodeTuple [paramsWord h,r.2])).map fun w => (r.1,w)) =
      (logJoint h d A).map f := by
    rw [logJoint,PMF.map_bind]
    apply congrArg (PMF.bind d)
    funext r
    rw [law r.2,PMF.map_comp,PMF.map_comp]
    rfl
  unfold listGuess listSuccess prob
  rw [eq,PMF.toOuterMeasure_map_apply]
  apply congrArg ENNReal.toReal
  apply (logJoint h d A).toOuterMeasure_apply_eq_of_inter_support_eq
  ext t
  constructor
  · rintro ⟨⟨l,_,equal,mem⟩,hs⟩
    have hl : l=t.2 := encodeTuple_injective equal
    refine ⟨?_,hs⟩
    change t.1 ∈ t.2
    simpa only [f,hl] using mem
  · rintro ⟨mem,hs⟩
    have hs' := hs
    obtain ⟨r,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hs'
    obtain ⟨l,hl,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨⟨l,cap r.2 l hl,rfl,mem⟩,hs⟩

theorem single_machine (h : ROM.Params) (d : Source) (A : Machine 1) (j : ℕ) (B : Machine)
    (law : Selects h A j B) : guess h d B = singleSuccess h d A j := by
  let f := fun t : Word × List Word => (t.1,t.2.getD j [])
  have eq : (d.bind fun r => (B.run (encodeTuple [paramsWord h,r.2])).map fun w => (r.1,w)) =
      (logJoint h d A).map f := by
    rw [logJoint,PMF.map_bind]
    apply congrArg (PMF.bind d)
    funext r
    rw [law r.2,PMF.map_comp,PMF.map_comp]
    rfl
  unfold guess prob singleSuccess
  rw [eq,PMF.toOuterMeasure_map_apply]
  unfold prob
  congr 2
  ext t
  exact eq_comm

end Foundations.ROMKDF
