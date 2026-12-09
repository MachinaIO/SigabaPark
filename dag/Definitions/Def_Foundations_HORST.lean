import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi

/-! # HORS and HORST (Boneh–Shoup, §14.4, pp. 593–594)

HORS opens the preimages at the indices of a fixed-weight subset. HORST
authenticates those same openings against a single Merkle root. Indices are
depth-bit strings. Each opening below carries its individual authentication
path, so shared sibling nodes may occur in more than one opening. -/
namespace Foundations.HORST

abbrev Index (d : ℕ) := Fin d → Bool

def tree {Y : Type*} (h : Y × Y → Y) : (d : ℕ) → (Index d → Y) → Y
  | 0, ys => ys Fin.elim0
  | d+1, ys => h (tree h d (fun j => ys (Fin.cons false j)),
                   tree h d (fun j => ys (Fin.cons true j)))

def siblings {Y : Type*} (h : Y × Y → Y) :
    (d : ℕ) → (Index d → Y) → Index d → List Y
  | 0, _, _ => []
  | d+1, ys, i => tree h d (fun j => ys (Fin.cons (!(i 0)) j)) ::
      siblings h d (fun j => ys (Fin.cons (i 0) j)) (Fin.tail i)

def climb {Y : Type*} (h : Y × Y → Y) : (d : ℕ) → Index d → Y → List Y → Option Y
  | 0, _, y, [] => some y
  | d+1, i, y, s::ss => (climb h d (Fin.tail i) y ss).map
      (fun u => h (if i 0 then (s,u) else (u,s)))
  | _, _, _, _ => none

theorem length_siblings {Y : Type*} (h : Y × Y → Y) : ∀ d (ys : Index d → Y) i,
    (siblings h d ys i).length = d
  | 0, _, _ => rfl
  | d+1, ys, i => by simp [siblings,length_siblings h d]

theorem honest_path {Y : Type*} (h : Y × Y → Y) : ∀ d (ys : Index d → Y) i,
    climb h d i (ys i) (siblings h d ys i) = some (tree h d ys)
  | 0, ys, i => by
    have he : i = Fin.elim0 := funext (fun j => j.elim0)
    rw [he]; rfl
  | d+1, ys, i => by
    have ih := honest_path h d (fun j => ys (Fin.cons (i 0) j)) (Fin.tail i)
    rw [Fin.cons_self_tail] at ih
    simp only [siblings,climb,ih,Option.map_some]
    cases hb : i 0 <;> simp [hb,tree]

theorem binding {Y : Type*} (h : Y × Y → Y) : ∀ d (ys : Index d → Y) i y ss,
    climb h d i y ss = some (tree h d ys) → y ≠ ys i →
    ∃ u v, u ≠ v ∧ h u = h v
  | 0, ys, i, y, [], hc, hn => by
    have he : i = Fin.elim0 := funext (fun j => j.elim0)
    exact False.elim (hn (he ▸ Option.some.inj hc))
  | 0, _, _, _, _::_, hc, _ => by cases hc
  | _+1, _, _, _, [], hc, _ => by cases hc
  | d+1, ys, i, y, s::ss, hc, hn => by
    let sub := fun j => ys (Fin.cons (i 0) j)
    have hn' : y ≠ sub (Fin.tail i) := by simpa [sub] using hn
    cases hd : climb h d (Fin.tail i) y ss with
    | none => simp [climb,hd] at hc
    | some z =>
      by_cases he : z = tree h d sub
      · exact binding h d sub (Fin.tail i) y ss (hd.trans (congrArg some he)) hn'
      · let pair := (tree h d (fun j => ys (Fin.cons false j)),tree h d (fun j => ys (Fin.cons true j)))
        refine ⟨if i 0 then (s,z) else (z,s),pair,?_,?_⟩
        · cases hb : i 0 <;> simp [sub,hb] at he ⊢ <;> simp_all [pair]
        · simpa [climb,hd,pair,tree] using hc

section Opening

variable {I M X Y : Type*} [DecidableEq I]
variable (P : M → Finset I) (f : X → Y)

def sign (sk : I → X) (m : M) : (i : P m) → X := fun i => sk i

def verify (pk : I → Y) (m : M) (σ : (i : P m) → X) := ∀ i, f (σ i) = pk i

theorem hors_honest (sk : I → X) (m : M) : verify P f (f ∘ sk) m (sign P sk m) :=
  fun _ => rfl

theorem new_index (ell : ℕ) (hw : ∀ m, (P m).card = ell) (hinj : Function.Injective P)
    {m m' : M} (hne : m' ≠ m) : ∃ i : P m', (i : I) ∉ P m := by
  classical
  by_contra! h
  have hs : P m' ⊆ P m := fun i hi => h ⟨i,hi⟩
  exact hne (hinj (Finset.eq_of_subset_of_card_le hs (by rw [hw,hw])))

theorem hors_extract (ell : ℕ) (hw : ∀ m, (P m).card = ell) (hinj : Function.Injective P)
    (pk : I → Y) (m m' : M) (hne : m' ≠ m) (σ : (i : P m') → X) (ha : verify P f pk m' σ) :
    ∃ i : P m', (i : I) ∉ P m ∧ f (σ i) = pk i := by
  obtain ⟨i,hi⟩ := new_index P ell hw hinj hne
  exact ⟨i,hi,ha i⟩
end Opening

section Compressed
variable {M X Y : Type*} {d : ℕ} (P : M → Finset (Index d)) (f : X → Y) (h : Y × Y → Y)

def treeSign (sk : Index d → X) (m : M) : (i : P m) → X × List Y :=
  fun i => (sk i,siblings h d (f ∘ sk) i)

def treeVerify (root : Y) (m : M) (sig : (i : P m) → X × List Y) :=
  ∀ i : P m, climb h d i (f (sig i).1) (sig i).2 = some root

theorem horst_honest (sk : Index d → X) (m : M) :
    treeVerify P f h (tree h d (f ∘ sk)) m (treeSign P f h sk m) := fun i => honest_path h d (f ∘ sk) i

theorem horst_extract (ell : ℕ) (hw : ∀ m, (P m).card = ell) (hinj : Function.Injective P)
    (pk : Index d → Y) (m m' : M) (hne : m' ≠ m) (σ : (i : P m') → X × List Y)
    (ha : treeVerify P f h (tree h d pk) m' σ) :
    (∃ i : P m', (i : Index d) ∉ P m ∧ f (σ i).1 = pk i) ∨ (∃ u v, u ≠ v ∧ h u = h v) := by
  classical
  obtain ⟨i,hi⟩ := new_index P ell hw hinj hne
  by_cases he : f (σ i).1 = pk i
  · exact Or.inl ⟨i,hi,he⟩
  · exact Or.inr (binding h d pk i _ _ (ha i) he)
end Compressed

end Foundations.HORST
