import Definitions.Def_Foundations_IndexedSignatureTree
import Mathlib.Tactic

/-! # Signed-input transcripts in an indexed signature tree

Boneh–Shoup Theorem 14.6, pp. 600–602. Each transcript entry records a
complete leaf and its message. Prefix and final-index tests reconstruct the
inputs signed at any node, including repeated certification of the same
child key. A forgery yields an indexed signature on a previously unsigned
input at a node visited on the forged path. -/
namespace Foundations.IndexedSignatureTree
variable {I K S W C : Type}

def issued (key : Node I → K × S) (serial : K → W) (log : List (List I × W))
    (v : List I) (i : I) (w : W) : Prop :=
  ∃ e ∈ log, (e.1 = v++[i] ∧ e.2 = w) ∨
    (∃ tail, tail ≠ [] ∧ e.1 = v++i::tail ∧ w = serial (key (v++[i])).1)

theorem first_forgery (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (log : List (List I × W))
    (m : W) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C)
    (hdepth : ∀ e ∈ log, e.1.length = (i::rest).length)
    (fresh : ∀ e ∈ log, e.2 ≠ m) (ha : check serial verify m (key []).1 (i::rest) cs last) :
    ∃ u j w c, ¬issued key serial log u j w ∧ verify (key u).1 j w c := by
  apply extract key serial hinj verify (issued key serial log) m [] i rest cs last _ _ ha
  · intro a j b he hne w h
    obtain ⟨e,hm,⟨hpath,hvalue⟩ | ⟨_,_,_,hv⟩⟩ := h
    · have hl := hdepth e hm
      have hh := congrArg List.length he
      simp [hpath] at hl
      simp at hh
      have hb : b.length ≠ 0 := fun z => hne (List.length_eq_zero_iff.mp z)
      omega
    · exact hv
  · intro a j he h
    obtain ⟨e,hm,⟨_,hv⟩ | ⟨b,hne,hpath,_⟩⟩ := h
    · exact fresh e hm hv
    · have hl := hdepth e hm
      have hh := congrArg List.length he
      simp [hpath] at hl
      simp at hh
      have hb : b.length ≠ 0 := fun z => hne (List.length_eq_zero_iff.mp z)
      omega

theorem consistent_index (key : Node I → K × S) (serial : K → W) (log : List (List I × W))
    (d : ℕ) (hl : ∀ e ∈ log, e.1.length = d)
    (uniqueLeaf : ∀ e ∈ log, ∀ e' ∈ log, e.1 = e'.1 → e.2 = e'.2)
    (v : List I) (i : I) (x y : W)
    (hx : issued key serial log v i x) (hy : issued key serial log v i y) : x = y := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  have hA := hl a ha
  have hB := hl b hb
  rcases hx with ⟨hax,hx⟩ | ⟨ta,hta,hax,hx⟩ <;>
    rcases hy with ⟨hby,hy⟩ | ⟨tb,htb,hby,hy⟩
  · exact hx.symm.trans ((uniqueLeaf a ha b hb (hax.trans hby.symm)).trans hy)
  · simp [hax] at hA; simp [hby] at hB
    have : tb.length ≠ 0 := fun h => htb (List.length_eq_zero_iff.mp h)
    omega
  · simp [hax] at hA; simp [hby] at hB
    have : ta.length ≠ 0 := fun h => hta (List.length_eq_zero_iff.mp h)
    omega
  · exact hx.trans hy.symm

def touched : List I → List I → List (List I)
  | _, [] => []
  | v, i::rest => v :: touched (v++[i]) rest

theorem length_touched (v path : List I) : (touched v path).length = path.length := by
  induction path generalizing v with
  | nil => rfl
  | cons a as ih => simp [touched,ih]

theorem node_budget [DecidableEq I] (d : ℕ) (log : List (List I × W))
    (hl : ∀ e ∈ log, e.1.length = d) :
    ((log.flatMap fun e => touched [] e.1).toFinset).card ≤ log.length*d := by
  apply (List.toFinset_card_le _).trans
  induction log with
  | nil => simp
  | cons a as ih =>
    have ha := hl a (by simp)
    have h := ih (fun e he => hl e (by simp [he]))
    simp only [List.flatMap_cons,List.length_append,length_touched,List.length_cons,Nat.add_mul,one_mul]
    omega
end Foundations.IndexedSignatureTree
