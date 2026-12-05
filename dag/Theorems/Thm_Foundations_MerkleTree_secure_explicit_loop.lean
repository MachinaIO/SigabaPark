import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

theorem Foundations.MerkleTree.secure_explicit_loop (q : MerkleTree.Params) (k secBits : ℕ) :
    ∃ C D : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleTree.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleTree.hParams q k) implh →
      CRHash.CollisionResistant (MerkleTree.hParams q k) implh →
      0 < q.digestLen →
      2 ^ secBits * (D * CRHash.cost implh ^ 16) ≤ 2 ^ k →
      ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f ∧
        (implADS.machine ADS.Alg.setup).cost ≤ C * CRHash.cost implh ∧
        (implADS.machine ADS.Alg.hash).cost ≤ C * CRHash.cost implh ^ 12 ∧
        (implADS.machine ADS.Alg.prove).cost ≤ C * CRHash.cost implh ^ 12 ∧
        ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
        ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  sorry
