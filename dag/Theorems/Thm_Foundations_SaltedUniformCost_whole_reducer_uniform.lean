import Definitions.Def_Foundations_SaltedUniformCost

open Foundations Foundations.SaltedUniformCost SigabaNeo

theorem Foundations.SaltedUniformCost.whole_reducer_uniform : ∃ c e : ℕ, ∀ (mode : Bool) (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (lim : ℕ),
    (SaltedReducerGame.reducer mode b k H lens A lim).cost ≤ c*(b+k+H.cost+(lens.map (·+11)).sum+A.cost+lim+1)^e := by
  sorry
