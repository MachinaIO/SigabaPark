import Definitions.Def_Foundations_PermutationDomains

open Foundations.PermutationDomains

/-- Theorem 4.15, including private coins and an explicit adaptive query budget. -/
theorem Foundations.PermutationDomains.separation {U V X : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (f : U → V) (q : ℕ) :
    (∀ (ask : Ask U X) (test : List (Entry U X) → Prop),
      |experiment id ask q test - experiment f ask q test| ≤ experiment id ask q (Bad f)) ∧
    (∀ (C : Type) [Fintype C] (μ : PMF C) (ask : C → Ask U X)
      (test : C → List (Entry U X) → Prop),
      |(∑ c, (μ c).toReal * experiment id (ask c) q (test c)) -
       (∑ c, (μ c).toReal * experiment f (ask c) q (test c))| ≤
        ∑ c, (μ c).toReal * experiment id (ask c) q (Bad f)) ∧
    (∀ (ask : Ask U X) (s : Tables U X), (log ask s q).length ≤ q) := by
  sorry
