import Definitions.Def_Foundations_TripleIdealCipher
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! Three-edge paths in a public ideal-cipher transcript. The congestion of a block pair
counts keys mapping the first block to the second. A union bound over congested pairs
controls an adaptive choice of transcript. -/
namespace Foundations.TripleIdealCipher
open PermutationDomains
def joined {K X : Type} (ks : Keys K) (t : List (Entry K X)) : Prop :=
  ∃ a b c d, (ks.1,a,b) ∈ t ∧ (ks.2.1,b,c) ∈ t ∧ (ks.2.2,c,d) ∈ t

abbrev Subkeys (K : Type) [Fintype K] (d : ℕ) :=
  ↥((Finset.univ : Finset K).powersetCard d)

def crowded {K X : Type} [Fintype K] (d : ℕ) (p : Tables K X) : Prop :=
  ∃ (x y : X) (s : Subkeys K d), ∀ j ∈ s.val, p j x = y

noncomputable def chainProbability {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] (ask : Ask K X) (q : ℕ) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFintype (Tables K X × Keys K)).toOuterMeasure
    {v | joined v.2 (log ask v.1 q)}).toReal
end Foundations.TripleIdealCipher
