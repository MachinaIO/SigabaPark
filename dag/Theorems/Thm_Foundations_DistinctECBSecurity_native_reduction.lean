import Definitions.Def_Foundations_DistinctECBSecurity

open Foundations SigabaNeo Cslib Foundations.DistinctECB.Game Foundations.DistinctECBChallenger

theorem Foundations.DistinctECBSecurity.native_reduction (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (A : Machine 1) :
    ∃ b, let D := machine s p L b A
      D.cost≤factor s p L b*A.cost ∧
      |outputsOne (realExp s p I L false A)-outputsOne (realExp s p I L true A)|≤2*|CBC.bcAdv p I D| := by
  sorry
