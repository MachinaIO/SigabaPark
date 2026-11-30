import Definitions.Def_Foundations_MerkleTree_LoopImpl
import Theorems.Thm_Foundations_MerkleTree_impl_exists

open SigabaNeo Foundations

theorem solution (q : MerkleTree.Params) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleTree.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleTree.hParams q k) implh →
      0 < q.digestLen →
      ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f ∧
        (implADS.machine ADS.Alg.setup).cost ≤ C * CRHash.cost implh ∧
        (implADS.machine ADS.Alg.hash).cost ≤ C * CRHash.cost implh ^ 12 ∧
        (implADS.machine ADS.Alg.prove).cost ≤ C * CRHash.cost implh ^ 12 := by
  obtain ⟨C, hC⟩ := MerkleTree.MTI.cost_mtLoopImpl_le q k secBits
  refine ⟨C, fun implh f hc hwd ht => ?_⟩
  obtain ⟨impl0, h0⟩ := Foundations.MerkleTree.impl_exists q k secBits implh f hc
  exact ⟨MerkleTree.MTI.mtLoopImpl q k secBits implh impl0,
    MerkleTree.MTI.isMT_mtLoopImpl q k secBits ht implh impl0 f h0 hwd, hC implh impl0⟩
