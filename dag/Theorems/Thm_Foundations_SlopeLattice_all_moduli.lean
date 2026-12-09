import Definitions.Def_Foundations_SlopeLatticeCounting

open Foundations SlopeLattice

theorem Foundations.SlopeLattice.all_moduli (q r : ℕ) [NeZero q] :
    ∃ bad : Finset (ZMod q), bad.card ≤ 16*r^2 ∧
      ∀ a ∉ bad, ∀ g : ℤ × ℤ,
        {u : ℤ × ℤ | (u.2 : ZMod q) = a*(u.1 : ZMod q) ∧
          |u.1-g.1| < (r:ℤ) ∧ |u.2-g.2| < (r:ℤ)}.Subsingleton := by
  sorry
