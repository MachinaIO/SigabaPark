import Definitions.Def_Foundations_OAEPMaskingROM
/-! # Canonical OAEP formatted data and the fixed eight-bit zero prefix
The one byte delimiter is written most-significant bit first. Decoding checks
the complete canonical format, byte alignment, the associated-data digest,
and the public message length bound (Boneh–Shoup Figure 12.7). -/
namespace Foundations.OAEPData
open ROM
def valid (z : ℕ) (d m : Word) : Prop := m.length%8=0 ∧ d.length+8+m.length≤z
instance (z : ℕ) (d m : Word) : Decidable (valid z d m) := inferInstanceAs (Decidable (_ ∧ _))
def block (z : ℕ) (d m : Word) := d ++ List.replicate (z-(d.length+1+m.length)) false ++ true::m
def afterMarker : Word → Option Word
  | [] => none
  | true::m => some m
  | false::tail => afterMarker tail

theorem strip (n : ℕ) (m : Word) : afterMarker (List.replicate n false ++ true::m) = some m := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,afterMarker] using ih

def read (z : ℕ) (d raw : Word) : Option Word := do
  let m ← afterMarker (raw.drop d.length)
  if valid z d m ∧ block z d m=raw then some m else none

theorem size {z : ℕ} {d m : Word} (h : valid z d m) : (block z d m).length=z := by
  have := h.2;simp [block];omega

theorem parse_iff (z : ℕ) (d raw m : Word) :
    read z d raw=some m ↔ valid z d m ∧ raw=block z d m := by
  constructor
  · intro h
    unfold read at h
    cases e : afterMarker (raw.drop d.length) with
    | none => simp [e] at h
    | some v =>
      rw [e] at h
      change (if valid z d v ∧ block z d v=raw then some v else none)=some m at h
      split at h
      · rename_i hv
        cases h
        exact ⟨hv.1,hv.2.symm⟩
      · contradiction
  · rintro ⟨h,rfl⟩
    have drop : (block z d m).drop d.length = List.replicate (z-(d.length+1+m.length)) false ++ true::m := by
      simp [block,List.append_assoc]
    simp [read,drop,strip,h]

def word (h z : ℕ) (c : OAEPMaskingROM.Pair) := List.replicate 8 false ++ c.1 ++ c.2
def split (h z : ℕ) (w : Word) : Option OAEPMaskingROM.Pair :=
  if w.length=8+h+z ∧ w.take 8=List.replicate 8 false then
    some ((w.drop 8).take h,w.drop (8+h)) else none

theorem split_word (h z : ℕ) (a b : Word) (ha : a.length=h) (hb : b.length=z) :
    split h z (word h z (a,b))=some (a,b) := by
  subst h;subst z
  unfold split
  rw [← List.drop_drop]
  simp [word,List.append_assoc,List.drop_append,List.take_append] <;> omega
end Foundations.OAEPData
