import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Attack Game 4.5 (Boneh–Shoup, pp. 160–161). A strategy chooses a label, direction and
argument from its previous replies. A log entry stores the label and the forward input/output
pair, including when the actual request was an inverse request. Logs are in reverse order.
A strategy may stop before the query budget expires. -/
namespace Foundations.PermutationDomains

abbrev Tables (U X : Type) := U → Equiv.Perm X
abbrev Entry (U X : Type) := U × X × X
abbrev Ask (U X : Type) := List (Entry U X) → Option (U × Bool × X)

def step {U X : Type} (p : Tables U X) (query : U × Bool × X) : Entry U X :=
  let (u,d,z) := query
  if d then (u,(p u).symm z,z) else (u,z,p u z)

def log {U X : Type} (ask : Ask U X) (p : Tables U X) : ℕ → List (Entry U X)
  | 0 => []
  | q+1 =>
    let t := log ask p q
    match ask t with
    | none => t
    | some a => step p a :: t

def Bad {U V X : Type} (f : U → V) (t : List (Entry U X)) : Prop :=
  ∃ u w a b c d, (u,a,b) ∈ t ∧ (w,c,d) ∈ t ∧ u ≠ w ∧ f u = f w ∧ (a = c ∨ b = d)

/-- Probability that the test accepts the transcript of an eagerly sampled permutation family.
The label map is identity in the split experiment and f in the coalesced experiment. -/
noncomputable def experiment {U V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (f : U → V) (ask : Ask U X) (q : ℕ) (test : List (Entry U X) → Prop) : ℝ :=
  ((Cslib.Probability.PMF.uniformOfFintype (Tables V X)).toOuterMeasure
    {p | test (log ask (fun u => p (f u)) q)}).toReal

end Foundations.PermutationDomains
