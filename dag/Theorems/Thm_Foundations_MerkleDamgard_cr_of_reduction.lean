import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.cr_of_reduction (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits F c : ℕ) (implh implMD : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool)
    (hmd : MerkleDamgard.IsMD q k secBits implh implMD f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh)
    (hred : ∀ A : Machine, ∃ B : Machine,
      MerkleDamgard.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c)
    (hbits : 2 ^ secBits * (F + c) ≤ 2 ^ k) :
    CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
      CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  sorry
