import Definitions.Def_Foundations_IDPrivateVerifier
import Definitions.Def_Foundations_IDBankPatch
import Definitions.Def_Foundations_IDRegisterWidth

/-! # Variable-width private verifier registers
The unused, live and retired encodings distinguish an empty private state
from a vacant slot. A table update preserves every other slot. -/
namespace Foundations.IDPrivateBank
open SigabaNeo Cslib IDHostCircuit MerkleBounds
abbrev Arg := ℕ × ℕ
def size (i : Arg) := i.1+i.2
abbrev input : Input Arg size where
  D := fun i => {w : W // w.length ≤ i.1}
  word := fun _ d => d.val
  cap := Prod.fst
  fits := fun _ d => d.property
  poly := linear (by intro i;unfold size;omega)
def live (vst : W) := encodeTuple [[true],vst]
def retired := encodeTuple [[false]]
theorem live_ne_retired (v : W) : live v≠retired := by
  intro e
  have eq := congrArg (nth 0) e
  simpa [live,retired,nth_tuple,List.getD] using eq
theorem firstWidth (p : ID.Params) (I : Impl ID.sig) (vk t : W) (v : W × W)
    (hv : v∈(ID.verify1 p I vk t).support) :
    v.1.length ≤ (I.machine ID.Alg.verify1).time ∧ v.2.length ≤ (I.machine ID.Alg.verify1).time := by
  unfold ID.verify1 out2 Impl.run at hv
  obtain ⟨l,hl,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hl
  have ht := MLoop.length_le_time_of_mem_run _ _ _ hw
  exact ⟨(SchnorrID.length_getD_decodeTuple_le _ _ _).trans ht,(SchnorrID.length_getD_decodeTuple_le _ _ _).trans ht⟩
theorem width (l : List W) (N : ℕ)
    (h : ∀ w∈l,w=[] ∨ w=retired ∨ ∃ s : W,s.length≤N ∧ w=live s) :
    (encodeTuple l).length≤l.length*(2*(2*N+4)+1) := by
  apply IDRegisterWidth.frames
  intro w hw
  rcases h w hw with rfl|rfl|⟨v,hv,rfl⟩
  · simp
  · simp [retired,GGM.length_encodeTuple']
  · simp [live,GGM.length_encodeTuple'];omega
theorem count : Poly size Prod.snd := linear (by intro i;unfold size;omega)
noncomputable def field (j : ℕ) := (root input).atField j
noncomputable def read : Wire input := lookup Prod.snd count (field 0) (field 1)
noncomputable def write : Wire input := IDBankPatch.patch Prod.snd count (field 0) (field 1) (field 2)
def packet (j : ℕ) (l : List W) (v : W) := encodeTuple [unary j,encodeTuple l,v]
theorem fields (i : Arg) (j : Fin i.2) (l : List W) (v : W) (cap : (packet j l v).length ≤ i.1) (n : ℕ) :
    (field n).value i ⟨packet j l v,cap⟩=[unary j,encodeTuple l,v].getD n [] :=
  (value_at ..).trans (nth_tuple _ _)
theorem load (N r : ℕ) (j : Fin r) (l : List W) (v : W) (cap : (packet j l v).length≤N) :
    (read.gate (N,r)).M.run (packet j l v)=PMF.pure (l.getD j []) := by
  let i : Arg := (N,r)
  let d : input.D i := ⟨packet j l v,cap⟩
  apply (read.run i d).trans
  apply congrArg PMF.pure
  change IDHostSelect.walk r ((field 0).value i d) ((field 1).value i d)=_
  rw [fields i j l v cap 0,fields i j l v cap 1]
  exact IDHostSelect.framed l j r j.isLt.le
theorem save (N r : ℕ) (j : Fin r) (l : List W) (v : W) (hj : j.val<l.length) (cap : (packet j l v).length≤N) :
    (write.gate (N,r)).M.run (packet j l v)=PMF.pure (encodeTuple (l.set j v)) := by
  let i : Arg := (N,r)
  let d : input.D i := ⟨packet j l v,cap⟩
  apply (write.run i d).trans
  apply congrArg PMF.pure
  exact (IDBankPatch.value Prod.snd count (field 0) (field 1) (field 2) i d j l hj
    (fields i j l v cap 0) (fields i j l v cap 1)).trans (congrArg (fun x => encodeTuple (l.set j x)) (fields i j l v cap 2))
end Foundations.IDPrivateBank
