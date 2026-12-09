import Definitions.Def_Foundations_MerkleTree_WrapperT

open SigabaNeo Foundations

theorem Foundations.MerkleTree.secure_explicit_trunc (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (implADS : Impl ADS.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hmt : MerkleTree.IsMT q k secBits implh implADS f)
    (hwd : CRHash.WellDefined (MerkleTree.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleTree.hParams q k) implh)
    (hQ : MerkleTree.PostSpecB q k implh f Q)
    (hbits : 2 ^ secBits * (MerkleTree.wrapFactor q k secBits implh Q *
      (500000 * (MerkleTree.truncM q).cost)) ≤ 2 ^ k) :
    ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
      ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  sorry
