import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.DiscreteLog.PohligHellman

open Cslib.Crypto

theorem Foundations.PrimeOrderDigits.subgroup_reduction {G : Type} [Group G] (g : G) (n x : ℕ)
    (hg : orderOf g = n) (hn : 0 < n) (hx : x < n) :
    (∀ D p : ℕ, p.Prime → D*p ∣ n →
      orderOf (g^(n/p)) = p ∧ ∃! t : Fin p,
        (g^x * g^(n-x%D))^(n/(D*p)) = (g^(n/p))^(t:ℕ) ∧
        x%(D*p) = x%D + D*(t:ℕ)) ∧
    (∀ (qs : List ℕ), qs.Pairwise Nat.Coprime → qs.prod = n →
      ∀ y < n, (∀ r ∈ qs, (g^(n/r))^y = (g^x)^(n/r)) → y = x) := by
  sorry
