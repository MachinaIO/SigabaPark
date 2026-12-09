import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.Def_Foundations_PrimeAccumulator

open Foundations.PrimeAccumulator

theorem solution {X G : Type} [DecidableEq X] [CommGroup G]
    (g : G) (H : X → ℕ) (hp : ∀ z, (H z).Prime) (s : Finset X) (x : X) :
    (x ∈ s → commit g H (s.erase x) ^ H x = commit g H s) ∧
    (x ∉ s → (∃ z ∈ s, H x = H z) ∨
      (nonmember g H s x).1 ^ H x * commit g H s ^ (nonmember g H s x).2 = g) := by
  constructor
  · intro hx
    simp only [commit, ← pow_mul, Finset.prod_erase_mul s H hx]
  · intro _
    by_cases hc : ∃ z ∈ s, H x = H z
    · exact Or.inl hc
    right
    let e := ∏ z ∈ s, H z
    have hcop : (H x).Coprime e := Nat.coprime_prod_right_iff.mpr fun z hz =>
      (Nat.coprime_primes (hp x) (hp z)).mpr fun h => hc ⟨z, hz, h⟩
    have hbez := Nat.gcd_eq_gcd_ab (H x) e
    rw [show (H x).gcd e = 1 from hcop] at hbez
    change (g ^ Nat.gcdA (H x) e) ^ H x * (g ^ e) ^ Nat.gcdB (H x) e = g
    rw [← zpow_natCast, ← zpow_natCast g e, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm (Nat.gcdA _ _), ← hbez]
    simp
