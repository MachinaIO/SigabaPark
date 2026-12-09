import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

theorem Foundations.MerkleTree.reduction_exists (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) :
    ∃ F c : ℕ, ∀ A : Machine, ∃ B : Machine,
      MerkleTree.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c := by
  sorry
