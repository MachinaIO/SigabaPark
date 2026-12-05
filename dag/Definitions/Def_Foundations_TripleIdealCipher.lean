import Definitions.Def_Foundations_PermutationDomains
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Boneh–Shoup, Theorem 4.13. Standard queries use the composition of three independently
keyed permutations. Public ideal queries use a selected member of the same random family.
Both interfaces support inverses. All experiments sample their tables eagerly; secret keys
are sampled independently with replacement. The real game discards the independent permutation at the standard label; it is auxiliary randomness for the coupling. -/
namespace Foundations.TripleIdealCipher
open PermutationDomains
abbrev Keys (K : Type) := K × K × K
def cascade {K X : Type} (p : Tables K X) : List K → Equiv.Perm X
  | [] => Equiv.refl X
  | j :: js => (p j).trans (cascade p js)

def table {K X : Type} (keys : Keys K) (p : Tables K X) : Tables (Option K) X
  | none => cascade p [keys.1,keys.2.1,keys.2.2]
  | some j => p j

noncomputable def real {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] (keys : Keys K) (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFintype (Tables (Option K) X)).toOuterMeasure
    {p | test (log ask (table keys (fun k => p (some k))) q)}).toReal

noncomputable def realGame {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) : ℝ :=
  (∑ ks : Keys K, real ks ask q test) / Fintype.card (Keys K)

def touches {K X : Type} (t : List (Entry (Option K) X)) (j : K) : Prop :=
  ∃ a b, (some j,a,b) ∈ t

def bad {K X : Type} (ks : Keys K) (t : List (Entry (Option K) X)) : Prop :=
  ¬ [ks.1,ks.2.1,ks.2.2].Nodup ∨
    (touches t ks.1 ∧ touches t ks.2.1 ∧ touches t ks.2.2)

end Foundations.TripleIdealCipher
