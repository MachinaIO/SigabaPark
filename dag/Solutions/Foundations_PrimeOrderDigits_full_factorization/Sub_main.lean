import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.DiscreteLog.PohligHellman

open Cslib.Crypto

theorem solution {G : Type} [Group G] (g : G) (n x m : ℕ)
    (hg : orderOf g = n) (hn : 0 < n) (hx : x < n)
    (p D r t : ℕ → ℕ) (start : D 0 = 1) (finish : D m = n)
    (prime : ∀ i < m, (p i).Prime) (prod : ∀ i < m, D (i+1) = D i*p i)
    (init : r 0 = 0) (digit : ∀ i < m, t i < p i)
    (update : ∀ i < m, r (i+1) = r i+D i*t i)
    (project : ∀ i < m, (g^x * g^(n-r i))^(n/(D i*p i)) = (g^(n/p i))^(t i)) :
    (∀ i < m, orderOf (g^(n/p i)) = p i ∧ (p i).Prime) ∧
    (∀ i ≤ m, r i = x % D i) ∧ r m = x := by
  have divides : ∀ j ≤ m, ∀ i ≤ j, D i ∣ D j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      exact dvd_rfl
    | succ j ih =>
      intro hj i hi
      by_cases h : i ≤ j
      · exact (ih (by omega) i h).trans ((prod j (by omega)) ▸ dvd_mul_right _ _)
      · obtain rfl : i = j+1 := by omega
        exact dvd_rfl
  have stepDiv (i : ℕ) (h : i < m) : D i*p i ∣ n := by
    rw [← prod i h, ← finish]
    exact divides m le_rfl _ (by omega)
  have inv : ∀ i ≤ m, r i = x % D i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [init, start, Nat.mod_one]
    | succ i ih =>
      intro h
      have hi : i < m := by omega
      have prev := ih (by omega)
      have eqn := project i hi
      rw [prev] at eqn
      have td := (pohligHellman_step g hg hn (stepDiv i hi) x (t i) (digit i hi)).1 eqn
      rw [update i hi, prod i hi, Nat.mod_mul, prev, td]
  refine ⟨?_, inv, by simpa [finish, Nat.mod_eq_of_lt hx] using inv m le_rfl⟩
  intro i hi
  have hpn : p i ∣ n := (dvd_mul_left _ _).trans (stepDiv i hi)
  refine ⟨?_, prime i hi⟩
  have h := orderOf_pow_orderOf_div (x := g) (n := p i) (by omega) (by simpa [hg] using hpn)
  simpa [hg] using h
