import Definitions.Def_Foundations_Game
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval

open Foundations

theorem Foundations.SlopeLattice.prime_uniqueness (q r : ℕ) [Fact q.Prime] (hr : 2*r ≤ q) :
    ∃ bad : Finset (ZMod q), bad.card ≤ 16*r^2 ∧
      ∀ a ∉ bad, ∀ g : ℤ × ℤ,
        {u : ℤ × ℤ | (u.2 : ZMod q) = a*(u.1 : ZMod q) ∧
          |u.1-g.1| < (r:ℤ) ∧ |u.2-g.2| < (r:ℤ)}.Subsingleton := by
  sorry
