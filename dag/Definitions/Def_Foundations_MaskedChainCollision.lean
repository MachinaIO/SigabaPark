import Definitions.Def_Foundations_Game
import Mathlib.Data.Nat.Factorization.Basic

/-! # Locating a collision in the masked iteration of Figure 8.15
The index of the mask is the 2-adic valuation of the one-based block index.
Length padding disambiguates unequal block counts at the last step.
-/
namespace Foundations.MaskedChainCollision
variable {D M : Type} [AddGroup D]
def index (i : ℕ) := (i+1).factorization 2

def inputs (h : D × M → D) (keys : ℕ → D) : ℕ → D → List M → List (D × M)
  | _,_,[] => []
  | i,x,m::ms =>
    let u := (keys (index i)+x,m)
    u :: inputs h keys (i+1) (h u) ms

def digest (h : D × M → D) (keys : ℕ → D) : ℕ → D → List M → D
  | _,x,[] => x
  | i,x,m::ms => digest h keys (i+1) (h (keys (index i)+x,m)) ms

theorem count (h : D × M → D) (k : ℕ → D) (i x) (ms : List M) :
    (inputs h k i x ms).length = ms.length := by induction ms generalizing i x <;> simp_all [inputs]

theorem locate (h : D × M → D) (k : ℕ → D) (i : ℕ) (x y : D) (ms ns : List M)
    (hlen : ms.length = ns.length) (hne : (x,ms) ≠ (y,ns))
    (he : digest h k i x ms = digest h k i y ns) :
    ∃ u ∈ inputs h k i x ms, ∃ v ∈ inputs h k i y ns, u ≠ v ∧ h u = h v := by
  induction ms generalizing i x y ns with
  | nil =>
    have hn : ns = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ns
    exact False.elim (hne (Prod.ext he rfl))
  | cons m ms ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      let u := (k (index i)+x,m)
      let v := (k (index i)+y,n)
      by_cases ht : (h u,ms) = (h v,ns)
      · have huv : u ≠ v := by
          intro huv
          have hx : x=y := add_left_cancel (congrArg Prod.fst huv)
          have hm : m=n := congrArg Prod.snd huv
          exact hne (Prod.ext hx (congrArg₂ List.cons hm (congrArg Prod.snd ht)))
        exact ⟨u,.head _,v,.head _,huv,congrArg Prod.fst ht⟩
      · obtain ⟨u',hu,v',hv,hh⟩ := ih (i+1) (h u) (h v) ns (by simpa using hlen) ht he
        exact ⟨u',.tail _ hu,v',.tail _ hv,hh⟩

theorem append_digest (h : D × M → D) (k : ℕ → D) (ms : List M) (i x m) :
    digest h k i x (ms++[m]) = h (k (index (i+ms.length))+digest h k i x ms,m) := by
  induction ms generalizing i x with
  | nil => simp [digest]
  | cons v vs ih =>
    rw [List.cons_append,digest,ih]
    simp [digest,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end Foundations.MaskedChainCollision
