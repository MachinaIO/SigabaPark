import Definitions.Def_Foundations_MerkleTree_Wrapper

open SigabaNeo Foundations

theorem solution (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) :
    ∃ F c : ℕ, ∀ A : Machine, ∃ B : Machine,
      MerkleTree.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c := by
  obtain ⟨Q, -, hQ⟩ := MerkleTree.exists_postSpec q k implh f
  exact ⟨MerkleTree.wrapFactor q k secBits implh Q, 0, fun A =>
    ⟨MerkleTree.wrapper q k secBits implh Q A,
      MerkleTree.isReduction_wrapper q k secBits implh f Q hQ A,
      (MerkleTree.cost_wrapper_le q k secBits implh Q A).trans (Nat.le_add_right _ _)⟩⟩
