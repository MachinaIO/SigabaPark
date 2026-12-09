import Definitions.Def_Foundations_MerkleTree_PostCost
import Theorems.Thm_Foundations_MerkleTree_impl_exists_loop
import Theorems.Thm_Foundations_MerkleTree_secure_explicit_trunc

open SigabaNeo Foundations

theorem solution (q : MerkleTree.Params) (k secBits : ℕ) :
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
  obtain ⟨C, hC⟩ := Foundations.MerkleTree.impl_exists_loop q k secBits
  obtain ⟨W, hW⟩ := MerkleTree.MTQ.wrapFactor_le q k secBits
  refine ⟨C, W * (500000 * (MerkleTree.truncM q).cost), fun implh f hc hwd hcr ht hb => ?_⟩
  obtain ⟨implADS, hmt, h1, h2, h3⟩ := hC implh f hc hwd ht
  have hsec := Foundations.MerkleTree.secure_explicit_trunc q k secBits implh implADS f
    (MerkleTree.MTQ.postQL q k implh) hmt hwd hcr
    (MerkleTree.MTQ.postSpecB_postQL q k ht implh f hc hwd) (by
      refine le_trans (Nat.mul_le_mul_left _ ?_) hb
      calc MerkleTree.wrapFactor q k secBits implh (MerkleTree.MTQ.postQL q k implh) *
            (500000 * (MerkleTree.truncM q).cost)
          ≤ (W * CRHash.cost implh ^ 16) * (500000 * (MerkleTree.truncM q).cost) :=
            Nat.mul_le_mul_right _ (hW implh)
        _ = _ := by ring)
  exact ⟨implADS, hmt, h1, h2, h3, hsec.1, hsec.2⟩
