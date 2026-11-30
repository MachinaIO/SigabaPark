import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

/-- The implementation and reduction coefficients share a fixed polynomial in the public
lengths and the number of leaves. At fixed dimensions, target level and compression cost, the
base security budget eventually dominates the polynomial dependence on its level. -/
theorem Foundations.MerkleTree.secure_uniform :
    ∃ K D : ℕ, ∀ (q : MerkleTree.Params) (k secBits : ℕ), 
      ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleTree.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleTree.hParams q k) implh →
      CRHash.CollisionResistant (MerkleTree.hParams q k) implh →
      0 < q.digestLen →
      2 ^ secBits * (K * (2 ^ q.depth + q.itemLen + q.digestLen + k + secBits + 1) ^ D * CRHash.cost implh ^ 16) ≤ 2 ^ k →
      ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f ∧
        (implADS.machine ADS.Alg.setup).cost ≤ K * (2 ^ q.depth + q.itemLen + q.digestLen + k + secBits + 1) ^ D * CRHash.cost implh ∧
        (implADS.machine ADS.Alg.hash).cost ≤ K * (2 ^ q.depth + q.itemLen + q.digestLen + k + secBits + 1) ^ D * CRHash.cost implh ^ 12 ∧
        (implADS.machine ADS.Alg.prove).cost ≤ K * (2 ^ q.depth + q.itemLen + q.digestLen + k + secBits + 1) ^ D * CRHash.cost implh ^ 12 ∧
        ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
        ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  sorry
