import Definitions.Def_Foundations_DistinctECBFairGame

open Foundations SigabaNeo Cslib Foundations.DistinctECBFairGame

theorem solution (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) :
    budget s p L A ≤ allowance (DistinctECBChallenger.factor s p L false)
      (DistinctECBChallenger.factor s p L true) A.cost := by
  exact DistinctECBFairGame.uniform_cost s p L A
