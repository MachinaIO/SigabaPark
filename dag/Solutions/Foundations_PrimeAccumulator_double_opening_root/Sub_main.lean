import Definitions.Def_Foundations_PrimeAccumulator

open Foundations.PrimeAccumulator

theorem solution {G : Type} [CommGroup G]
    (g c a b : G) (p : ℕ) (γ : ℤ) (hp : p.Prime)
    (hm : a ^ p = c) (hn : b ^ p * c ^ γ = g) :
    1 < p ∧ (b * a ^ γ) ^ p = g := by
  refine ⟨hp.one_lt, ?_⟩
  rw [mul_pow, ← zpow_natCast (a ^ γ), ← zpow_mul, mul_comm γ, zpow_mul,
    zpow_natCast, hm, hn]
