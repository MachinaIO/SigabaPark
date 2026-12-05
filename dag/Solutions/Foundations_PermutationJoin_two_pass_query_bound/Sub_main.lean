import Definitions.Def_Foundations_PermutationJoin

open Foundations SigabaNeo Cslib Foundations.PermutationJoin

theorem solution (k n Q : ℕ) (F : Key k → BlockCipher.Perms n) (x y : Fin Q → Block n)
    (valid : ∃ a b,∀ i,F b (F a (x i))=y i) :
    (calls k Q).length+(calls k Q).length=2*Q*2^k ∧
    ∃ a b,solve F x y=some (a,b) ∧ ∀ i,F b (F a (x i))=y i := by
  exact PermutationJoin.certified k n Q F x y valid
