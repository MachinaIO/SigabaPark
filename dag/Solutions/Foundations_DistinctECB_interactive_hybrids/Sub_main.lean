import Definitions.Def_Foundations_DistinctECBHybrid

open Foundations SigabaNeo Cslib Foundations.DistinctECB.Game

theorem solution (s : ℕ) (p : BlockCipher.Params)
    (E : Impl BlockCipher.sig) (L : ℕ) (A : Machine 1) :
    (∀ b, realExp s p E L b A = hybrid s p L (BlockCipher.realPerm p E) b A) ∧
    idealExp s p L false A = idealExp s p L true A ∧
    ∃ b : Bool, |outputsOne (realExp s p E L false A) - outputsOne (realExp s p E L true A)| ≤
      2*|outputsOne (hybrid s p L (BlockCipher.realPerm p E) b A) -
        outputsOne (hybrid s p L (BlockCipher.idealPerm p) b A)| := by
  exact ⟨fun b => real_eq s p E L b A, equal_ideal .., advantage ..⟩
