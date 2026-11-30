import Definitions.Def_Foundations_MerkleDamgard_SecurityCostP
import Definitions.Def_Foundations_MerkleDamgard_TransferP

open SigabaNeo Foundations Foundations.MerkleDamgard

theorem solution :
    ∃ K D : ℕ, ∀ (q : MerkleDamgard.Params) (k secBits : ℕ), q.Valid → 0 < q.chainLen → 
      ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh →
      2 ^ secBits * (K * (q.blockLen + q.chainLen + q.lenBits + q.maxLen + k + secBits + 1) ^ D * CRHash.cost implh ^ 16) ≤ 2 ^ k →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ K * (q.blockLen + q.chainLen + q.lenBits + q.maxLen + k + secBits + 1) ^ D * CRHash.cost implh ^ 10 ∧
        CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
        CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  obtain ⟨K,D,H⟩ := MDU.impl_poly
  obtain ⟨J,E,R⟩ := MDU.reduction_poly
  refine ⟨K+J,D+E,fun q k sb hq hn implh f hf hwd hcr hbits => ?_⟩
  let i : MDU.Param := ⟨q,k,sb,hq⟩
  let Z := MDU.z i+1
  have hz : 1 ≤ Z := by dsimp [Z]; omega
  have hcost := H i implh
  have hmd := MDL.isMD_mdLoopImpl q k sb hq hn implh f hf (MDQ.length_f_of_wd q k implh f hf hwd)
  have hd : K*Z^D ≤ (K+J)*Z^(D+E) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hz (by omega))
  have he : J*Z^E ≤ (K+J)*Z^(D+E) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hz (by omega))
  refine ⟨_,hmd,hcost.trans (Nat.mul_le_mul_right _ hd),?_⟩
  apply MDU.Transfer.secure q hq k sb ((K+J)*Z^(D+E)*CRHash.cost implh^16) 0 implh _ f hmd hwd hcr
  · intro A
    exact ⟨_,MDP.reductionP q k sb hq hn implh f hf hwd A,
      (R i implh A).trans (by simp only [Nat.add_zero]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))⟩
  · simpa [Z,MDU.z,i] using hbits
