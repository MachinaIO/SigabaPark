import Definitions.Def_Foundations_MerkleTree_WrapperT
import Theorems.Thm_Foundations_MerkleTree_secure_of_reduction

open SigabaNeo Foundations

theorem solution (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (implADS : Impl ADS.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hmt : MerkleTree.IsMT q k secBits implh implADS f)
    (hwd : CRHash.WellDefined (MerkleTree.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleTree.hParams q k) implh)
    (hQ : MerkleTree.PostSpecB q k implh f Q)
    (hbits : 2 ^ secBits * (MerkleTree.wrapFactor q k secBits implh Q *
      (500000 * (MerkleTree.truncM q).cost)) ≤ 2 ^ k) :
    ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
      ADS.Secure (MerkleTree.adsParams q secBits) implADS :=
  Foundations.MerkleTree.secure_of_reduction q k secBits
    (MerkleTree.wrapFactor q k secBits implh Q * (500000 * (MerkleTree.truncM q).cost)) 0
    implh implADS f hmt hwd hcr
    (fun A => ⟨MerkleTree.wrapperT q k secBits implh Q A,
      MerkleTree.isReduction_wrapperT q k secBits implh f Q hQ A,
      (MerkleTree.cost_wrapperT_le q k secBits implh Q A).trans (Nat.le_add_right _ _)⟩)
    (by rw [Nat.add_zero]; exact hbits)
