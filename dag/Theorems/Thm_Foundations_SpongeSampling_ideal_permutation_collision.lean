import Definitions.Def_Foundations_SpongeGames

open Cslib Foundations Foundations.SpongeSampling Cslib.OracleComp

theorem Foundations.SpongeSampling.ideal_permutation_collision  {r c v : ℕ} (hr : 0 < r) (hv : v ≤ r) (k Q : ℕ)
    (coins : PMF (Program (State r c) Messages)) (hq : ∀ a ∈ coins.support, IsQueryBounded (check a) Q) :
    ((coins.bind (game hv k)) true).toReal ≤
      (Q : ℝ)*(Q-1)/(2^v) + (Q : ℝ)*(Q+1)/(2^c) := by sorry
