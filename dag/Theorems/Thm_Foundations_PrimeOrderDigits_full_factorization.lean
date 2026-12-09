import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.DiscreteLog.PohligHellman

open Cslib.Crypto

theorem Foundations.PrimeOrderDigits.full_factorization {G : Type} [Group G] (g : G) (n x m : ℕ)
    (hg : orderOf g = n) (hn : 0 < n) (hx : x < n)
    (p D r t : ℕ → ℕ) (start : D 0 = 1) (finish : D m = n)
    (prime : ∀ i < m, (p i).Prime) (prod : ∀ i < m, D (i+1) = D i*p i)
    (init : r 0 = 0) (digit : ∀ i < m, t i < p i)
    (update : ∀ i < m, r (i+1) = r i+D i*t i)
    (project : ∀ i < m, (g^x * g^(n-r i))^(n/(D i*p i)) = (g^(n/p i))^(t i)) :
    (∀ i < m, orderOf (g^(n/p i)) = p i ∧ (p i).Prime) ∧
    (∀ i ≤ m, r i = x % D i) ∧ r m = x := by
  sorry
