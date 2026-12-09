import Definitions.Def_Foundations_IDMarkedDispatch
import Definitions.Def_Foundations_FDHDynamicExtraction

/-! # Native processing of runtime FDH challenge and candidate packets
The public key and image are loaded from the supplied input. The terminal
decoder checks canonical framing so malformed candidates receive the same
default as the signature experiment. All wire costs include their descriptions. -/
namespace Foundations.FDHRuntimeWires
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds
def input : Input ℕ id where
  D := fun B => {w : Word // w.length≤B}
  word := fun _ w => w.val
  cap := id
  fits := fun _ w => w.property
  poly := linear (by intro;dsimp;omega)
noncomputable def raw := root input
noncomputable def field (j : ℕ) := raw.atField j
noncomputable def decode := IDMarkedDispatch.choose raw (tupleW [field 0,field 1]) (field 1) (literal input [])
noncomputable def decoder (B : ℕ) := (decode.gate B).M

theorem decodeWord (w : Word) :
    (if w=encodeTuple [nth 0 w,nth 1 w] then nth 1 w else [])=FDHDynamicExtraction.candidate w := by
  cases eq : decodeArgs 2 w with
  | none =>
    have ne : w≠encodeTuple [nth 0 w,nth 1 w] := by
      intro hit
      have h := CPACipher.decodeArgs_encodeTuple [nth 0 w,nth 1 w]
      rw [←hit] at h
      change decodeArgs 2 w=some _ at h;rw [eq] at h;contradiction
    simp [FDHDynamicExtraction.candidate,eq,ne]
  | some ws =>
    obtain ⟨len,can⟩ := EtM.decodeArgs_some eq
    obtain ⟨m,sg,rfl⟩ := List.length_eq_two.mp len
    rw [←can]
    have dec : decodeArgs 2 (encodeTuple [m,sg])=some [m,sg] := CPACipher.decodeArgs_encodeTuple [m,sg]
    simp [FDHDynamicExtraction.candidate,dec,nth_tuple,List.getD]

theorem decoded (B : ℕ) (w : Word) (hw : w.length≤B) :
    (decoder B).run w=PMF.pure (FDHDynamicExtraction.candidate w) := by
  let d : input.D B := ⟨w,hw⟩
  have fa (j : ℕ) : (field j).value B d=nth j w := value_at raw j B d
  have join : (tupleW [field 0,field 1]).value B d=encodeTuple [nth 0 w,nth 1 w] := by
    rw [tuple_value [field 0,field 1] B d]
    simp only [List.map_cons,List.map_nil,fa]
  calc
    _ = PMF.pure (decode.value B d) := decode.run B d
    _ = _ := by
      apply congrArg PMF.pure
      change (if w=(tupleW [field 0,field 1]).value B d then (field 1).value B d else [])=_
      rw [join,fa]
      exact decodeWord w

theorem uniform : ∃ K d : ℕ,∀ B,(decoder B).cost≤K*(B+1)^d := by
  obtain ⟨K,d,h⟩ := decode.cost
  exact ⟨K,d,fun B => (decode.gate B).cost.trans (h B)⟩

/-- Fetch the retained source from the saved record, preserve the record verbatim. -/
noncomputable def fetchWire := tupleW [(field 1).atField 0,field 1]
noncomputable def fetch (B : ℕ) := (fetchWire.gate B).M
theorem fetchRun (B : ℕ) (q src : Word) (rest : List Word) (fit : (encodeTuple [q,encodeTuple (src::rest)]).length≤B) :
    (fetch B).run (encodeTuple [q,encodeTuple (src::rest)])=PMF.pure (encodeTuple [src,encodeTuple (src::rest)]) := by
  let d : input.D B := ⟨_,fit⟩
  change (fetchWire.gate B).M.run (input.word B d)=_
  rw [fetchWire.run,fetchWire,tuple_value]
  simp [field,value_at,raw,root,input,d,nth_tuple,List.getD]
end Foundations.FDHRuntimeWires
