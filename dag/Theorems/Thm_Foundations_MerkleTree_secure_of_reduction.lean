import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations

theorem Foundations.MerkleTree.secure_of_reduction (q : MerkleTree.Params)
    (k secBits F c : ℕ) (implh : Impl CRHash.sig) (implADS : Impl ADS.sig)
    (f : List Bool → List Bool → List Bool)
    (hmt : MerkleTree.IsMT q k secBits implh implADS f)
    (hwd : CRHash.WellDefined (MerkleTree.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleTree.hParams q k) implh)
    (hred : ∀ A : Machine, ∃ B : Machine,
      MerkleTree.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c)
    (hbits : 2 ^ secBits * (F + c) ≤ 2 ^ k) :
    ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
      ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  sorry
