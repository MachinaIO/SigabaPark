import Definitions.Def_Foundations_Impl_GGM
import CslibFrontier.Probability.PMF.Map

/-! The level transition in variable-depth GGM (Boneh–Shoup, Theorem 4.11).
A query stopping at a level may see its seed. Prefix-freeness permits the simulator
to use an independent table for these short queries, even for adaptive transcripts. -/
namespace Foundations.PrefixFreeLevel
open Cslib Probability.PMF

abbrev Path (ell : ℕ) := {w : List Bool // w.length ≤ ell}

noncomputable instance (ell : ℕ) : Fintype (Path ell) := by
  let f (z : (k : Fin (ell+1)) × (Fin k.val → Bool)) : Path ell :=
    ⟨List.ofFn z.2, by simp; omega⟩
  exact Fintype.ofSurjective f (fun w => ⟨⟨⟨w.val.length, by have := w.property; omega⟩,
    fun i => w.val[i]⟩, Subtype.ext (by simp [f])⟩)

def index {ell : ℕ} (j : ℕ) (x : Path ell) : Path ell :=
  ⟨x.val.take j, by simp only [List.length_take]; exact (min_le_right ..).trans x.property⟩

abbrev History (ell : ℕ) := List (Path ell × List Bool)
abbrev Ask (ell : ℕ) := History ell → Option (Path ell)

def trace {ell : ℕ} (ask : Ask ell) (answer : Path ell → List Bool) : ℕ → History ell
  | 0 => []
  | q+1 =>
    let t := trace ask answer q
    match ask t with
    | none => t
    | some x => (x,answer x) :: t

def Free {ell : ℕ} (t : History ell) : Prop :=
  ∀ x y : Path ell, x ∈ t.map Prod.fst → y ∈ t.map Prod.fst →
    x.val <+: y.val → x = y

private theorem replay {ell : ℕ} (ask : Ask ell) (a b : Path ell → List Bool) (q : ℕ)
    (h : ∀ x ∈ (trace ask a q).map Prod.fst, a x = b x) : trace ask b q = trace ask a q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have incl : ∀ x ∈ (trace ask a q).map Prod.fst, x ∈ (trace ask a (q+1)).map Prod.fst := by
      intro x hx
      cases he : ask (trace ask a q) <;> simp [trace,he,hx]
    rw [trace, ih (fun x hx => h x (incl x hx))]
    cases he : ask (trace ask a q) with
    | none => simp [trace,he]
    | some y =>
      simp [trace,he,h y (by simp [trace,he])]

abbrev Table (ell n : ℕ) := Path ell → (Fin n → Bool) × (Fin n → Bool)

def answer {ell n : ℕ} (f : List Bool → List Bool) (j : ℕ) (split : Bool)
    (s : Table ell n) (x : Path ell) : List Bool :=
  let pair := s (index j x)
  let seed := if split && decide (x.val.length ≤ j) then pair.2 else pair.1
  GGM.gstar n f (List.ofFn seed) (x.val.drop j)

private def mark {ell : ℕ} (j : ℕ) (t : History ell) (u : Path ell) : Prop :=
  ∃ x ∈ t.map Prod.fst, x.val.length ≤ j ∧ index j x = u

private noncomputable def swap {ell n : ℕ} (j : ℕ) (t : History ell) : Table ell n ≃ Table ell n := by
  classical
  exact Equiv.piCongrRight (fun u => if mark j t u then Equiv.prodComm _ _ else Equiv.refl _)

private theorem consistent {ell : ℕ} (j : ℕ) (t : History ell) (h : Free t)
    (x : Path ell) (hx : x ∈ t.map Prod.fst) :
    mark j t (index j x) ↔ x.val.length ≤ j := by
  constructor
  · rintro ⟨y,hy,hj,hi⟩
    have hev : y.val = x.val.take j := by
      simpa [index,List.take_of_length_le hj] using congrArg Subtype.val hi
    have hp : y.val <+: x.val := hev ▸ List.take_prefix j x.val
    simpa [← h y x hy hx hp] using hj
  · intro hj
    exact ⟨x,hx,hj,rfl⟩

private theorem same {ell n : ℕ} (f : List Bool → List Bool) (j : ℕ)
    (t : History ell) (h : Free t) (s : Table ell n) (x : Path ell) (hx : x ∈ t.map Prod.fst) :
    answer f j true (swap j t s) x = answer f j false s x := by
  classical
  have hm := consistent j t h x hx
  by_cases hs : x.val.length ≤ j
  · simp [answer,swap,Pi.map,hs,hm.mpr hs]
  · simp [answer,swap,Pi.map,hs,mt hm.mp hs]

/-- Splitting the seed table leaves the full transcript distribution unchanged for a
prefix-free adaptive schedule. The number of requests is bounded by q. -/
theorem split_law (ell n j q : ℕ) (f : List Bool → List Bool) (ask : Ask ell)
    (legal : ∀ (b : Bool) (s : Table ell n), Free (trace ask (answer f j b s) q)) :
    (uniformOfFintype (Table ell n)).map (fun s => trace ask (answer f j false s) q) =
    (uniformOfFintype (Table ell n)).map (fun s => trace ask (answer f j true s) q) := by
  classical
  let run := fun b (s : Table ell n) => trace ask (answer f j b s) q
  ext t
  by_cases ht : Free t
  · let E := swap (n := n) j t
    have he (s : Table ell n) : run false s = t ↔ run true (E s) = t := by
      constructor
      · intro hh
        rw [← hh]
        apply replay
        intro x hx
        exact (same f j t ht s x (hh ▸ hx)).symm
      · intro hh
        rw [← hh]
        apply replay
        intro x hx
        exact same f j t ht s x (hh ▸ hx)
    conv_rhs => rw [← uniformOfFintype_map_equiv E, PMF.map_comp]
    simp only [PMF.map_apply, Function.comp_apply]
    apply tsum_congr
    intro s
    by_cases h : run false s = t
    · simp [show trace ask (answer f j false s) q = t from h,
        show trace ask (answer f j true (E s)) q = t from (he s).mp h]
    · simp [show t ≠ trace ask (answer f j false s) q from Ne.symm h,
        show t ≠ trace ask (answer f j true (E s)) q from Ne.symm (mt (he s).mpr h)]
  · have ne (b : Bool) (s : Table ell n) : trace ask (answer f j b s) q ≠ t :=
      fun he => ht (he ▸ legal b s)
    simp [PMF.map_apply, fun b s => Ne.symm (ne b s)]

end Foundations.PrefixFreeLevel
