import Definitions.Def_Foundations_DistinctECBFairGame

open Foundations SigabaNeo Cslib Foundations.DistinctECBFairGame Foundations.DistinctECB.Game

theorem solution (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (A : Machine 1) :
    let B := machine s p L A
    B.cost=budget s p L A ∧
    |outputsOne (realExp s p I L false A)-outputsOne (realExp s p I L true A)|=2*|CBC.bcAdv p I B| := by
  exact DistinctECBFairGame.exact_gap s p I L hn hc A
