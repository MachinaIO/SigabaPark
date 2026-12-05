import Definitions.Def_Foundations_MerkleDamgard_WrapperT

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.cr_explicit_trunc (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits : ℕ) (implh implMD : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hmd : MerkleDamgard.IsMD q k secBits implh implMD f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh)
    (hQ : MerkleDamgard.PostSpecB q k implh f Q)
    (hbits : 2 ^ secBits * (MerkleDamgard.wrapFactor q k secBits implh Q *
      (500000 * (MerkleDamgard.truncM q).cost)) ≤ 2 ^ k) :
    CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
      CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  sorry
