import Definitions.Def_Foundations_PrimeAccumulator

open Foundations.PrimeAccumulator

theorem Foundations.PrimeAccumulator.double_opening_root {G : Type} [CommGroup G]
    (g c a b : G) (p : ℕ) (γ : ℤ) (hp : p.Prime)
    (hm : a ^ p = c) (hn : b ^ p * c ^ γ = g) :
    1 < p ∧ (b * a ^ γ) ^ p = g := by
  sorry
