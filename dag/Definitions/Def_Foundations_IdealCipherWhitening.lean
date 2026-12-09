import Definitions.Def_Foundations_PermutationDomains
import CslibFrontier.Probability.PMF.Map

/-! The EX construction (4.37) and Attack Game 4.1 with a public ideal cipher. Standard and
ideal queries support both directions. On an additive group, internal input/output coordinates
are obtained by adding the two pads. Thus the visible output subtracts the second pad; on XOR
blocks subtraction and addition coincide. The pad distribution may correlate its two coordinates.
The finite sums are expectations over the actual uniform permutation families. -/
namespace Foundations.IdealCipherWhitening
open PermutationDomains

noncomputable def avg {A : Type} [Fintype A] (h : A → ℝ) : ℝ := (∑ a, h a) / Fintype.card A

noncomputable def observe {K X : Type} (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) (s : Tables (Option K) X) : ℝ := by
  classical
  exact if test (log ask s q) then 1 else 0

def label {K : Type} (k : K) : Option K → K := fun u => u.getD k

def wire {K X : Type} [AddGroup X] (a : X) : Option K → Equiv.Perm X
  | none => Equiv.addRight a
  | some _ => Equiv.refl X

def visible {K X : Type} [AddGroup X] (pad : X × X) (p : Tables (Option K) X) :
    Tables (Option K) X :=
  fun u => ((wire pad.1 u).trans (p u)).trans (wire pad.2 u).symm

noncomputable def realGame {K X : Type} [Fintype K] [DecidableEq K] [AddGroup X]
    [Fintype X] [DecidableEq X] (pads : PMF (X × X)) (ask : Ask (Option K) X)
    (q : ℕ) (test : List (Entry (Option K) X) → Prop) : ℝ :=
  ∑ v : K × X × X, ((pads v.2).toReal / Fintype.card K) * avg (fun p : Tables K X =>
    observe ask q test (visible v.2 (fun u => p (label v.1 u))))

noncomputable def idealGame {K X : Type} [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) : ℝ :=
  avg fun p : Tables (Option K) X => observe ask q test p

/-- The two independent query limits count standard and public-cipher requests. -/
def Limited {K X : Type} (ask : Ask (Option K) X) (q qs qi : ℕ) : Prop :=
  ∀ p : Tables (Option K) X, let t := log ask p q
    (t.filter fun e => e.1.isNone).length ≤ qs ∧ (t.filter fun e => e.1.isSome).length ≤ qi

/-- Every atom of either pad marginal has mass at most 1/m. Uniform marginals on an
m-element subset satisfy this even when the two pads coincide. -/
def PadBound {X : Type} [Fintype X] [DecidableEq X] (pads : PMF (X × X)) (m : ℕ) : Prop :=
  ∀ x, (∑ w : X × X, if w.1 = x then (pads w).toReal else 0) ≤ 1 / (m : ℝ) ∧
       (∑ w : X × X, if w.2 = x then (pads w).toReal else 0) ≤ 1 / (m : ℝ)

end Foundations.IdealCipherWhitening

namespace Foundations.IdealCipherWhitening
open Cslib.Probability.PMF

/-- The source condition of Theorem 4.14: both marginals are uniform on the same subset.
The joint distribution is arbitrary, including identical whitening pads. -/
theorem subset_marginals {X : Type} [Fintype X] [DecidableEq X] (s : Finset X) [Nonempty s]
    (pads : PMF (X × X))
    (h₀ : pads.map Prod.fst = (uniformOfFintype s).map Subtype.val)
    (h₁ : pads.map Prod.snd = (uniformOfFintype s).map Subtype.val) : PadBound pads s.card := by
  classical
  have atom (x : X) : (((uniformOfFintype s).map Subtype.val) x).toReal ≤ 1/(s.card:ℝ) := by
    rw [map_apply_toReal]
    by_cases h : x ∈ s
    · let i : s := ⟨x,h⟩
      rw [Finset.sum_eq_single i]
      · simp [i,uniformOfFintype]
      · intro b _ hb
        exact if_neg (fun he => hb (Subtype.ext he.symm))
      · simp
    · simp [fun i : s => show x ≠ i.val from fun he => h (he ▸ i.property)]
  intro x
  constructor
  · simpa only [← h₀,map_apply_toReal,eq_comm] using atom x
  · simpa only [← h₁,map_apply_toReal,eq_comm] using atom x

end Foundations.IdealCipherWhitening
