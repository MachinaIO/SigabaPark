import Definitions.Def_Foundations_MerkleTree_Wrapper

open SigabaNeo Foundations

theorem solution (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine)
    (hQ : MerkleTree.PostSpec q k implh f Q) (A : Machine) :
    MerkleTree.IsReduction q k secBits implh f A (MerkleTree.wrapper q k secBits implh Q A) ∧
      (MerkleTree.wrapper q k secBits implh Q A).cost ≤
        MerkleTree.wrapFactor q k secBits implh Q * A.cost :=
  ⟨MerkleTree.isReduction_wrapper q k secBits implh f Q hQ A,
    MerkleTree.cost_wrapper_le q k secBits implh Q A⟩
