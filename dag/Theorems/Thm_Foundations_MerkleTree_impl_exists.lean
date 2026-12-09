import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

theorem Foundations.MerkleTree.impl_exists (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : MerkleTree.CompressesBy q k implh f) :
    ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f := by
  sorry
