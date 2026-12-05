import Definitions.Def_Foundations_MerkleTree_ImplementationP
import Definitions.Def_Foundations_MerkleTree_SecurityCostP
import Definitions.Def_Foundations_MerkleTree_TransferP

open SigabaNeo Foundations Foundations.MerkleTree

theorem solution :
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
  obtain ⟨H,hH,hash⟩ := MTU.hCost
  obtain ⟨P,hP,prove⟩ := MTU.pCost
  obtain ⟨L,E,red⟩ := MTU.reduction_poly
  let S (i : MTU.Param) := 500000*(MTI.setMT i.q i.k i.sb).cost
  have hS : MerkleBounds.Poly MTU.z S := (MerkleBounds.const 500000).mul MTU.setupCost
  obtain ⟨K,D,B⟩ := ((hS.add hH).add hP).add ((MerkleBounds.const L).mul (MTU.hz.pow E))
  refine ⟨K,D,fun q k sb implh f hc hwd hcr ht hbits => ?_⟩
  let i : MTU.Param := ⟨q,k,sb⟩
  let c := CRHash.cost implh
  let T := MerkleDamgard.setupTime implh
  let Mh := implh.machine CRHash.Alg.hash
  let Ms := implh.machine CRHash.Alg.setup
  have he : c = Ms.time+Mh.time+(Ms.descLen+Mh.descLen) := rfl
  have hMh : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hMs : Ms.cost ≤ c := by unfold Machine.cost; omega
  have h1 := Mh.one_le_cost.trans hMh
  have hT : T ≤ c := by change Ms.time ≤ c; omega
  have bound : S i + H i + P i + L*(MTU.z i+1)^E ≤ K*(MTU.z i+1)^D := B i
  have hmt := MTU.isMT_implementation q k sb ht implh f hc hwd
  refine ⟨_,hmt,?_,?_,?_,?_⟩
  · rw [MTU.mt_setup]
    exact (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul
      (show S i ≤ K*(MTU.z i+1)^D by omega) hMs)
  · rw [MTU.mt_hash]
    exact (hash i Mh T c h1 hMh hT).trans (Nat.mul_le_mul_right _ (by omega : H i ≤ K*(MTU.z i+1)^D))
  · rw [MTU.mt_prove]
    exact (prove i Mh T c h1 hMh hT).trans (Nat.mul_le_mul_right _ (by omega : P i ≤ K*(MTU.z i+1)^D))
  · apply MTU.Transfer.secure q k sb (K*(MTU.z i+1)^D*c^16) 0 implh _ f hmt hwd hcr
    · intro A
      refine ⟨_,MerkleTree.isReduction_wrapperP q k sb implh f _ (MTP.postSpecB_postQP q k ht implh f hc hwd) A,?_⟩
      simp only [Nat.add_zero]
      exact (red i implh A).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by omega : L*(MTU.z i+1)^E ≤ K*(MTU.z i+1)^D)))
    · simpa [i,MTU.z,c] using hbits
