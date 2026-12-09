import Definitions.Def_Foundations_SaltedReducerCost

open Foundations Foundations.SaltedReducerCost SigabaNeo HashSignS SaltedSignatureReducer

theorem Foundations.SaltedReducerCost.full_inliner_bound (A : Machine 1) (M P : Machine) (lens : List ℕ) (lim : ℕ) :
    (machine A M P lens lim).cost ≤
      factK 2 1 1*(scale M.cost P.cost (driver A P).time lim lens)^20*(driver A P).cost := by
  sorry
