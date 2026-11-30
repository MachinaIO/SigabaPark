import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

/-- The implementation and reduction coefficients share a fixed polynomial in the public
lengths. At fixed dimensions, target level and compression cost, the
base security budget eventually dominates the polynomial dependence on its level. -/
theorem Foundations.MerkleDamgard.cr_uniform :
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
  sorry
