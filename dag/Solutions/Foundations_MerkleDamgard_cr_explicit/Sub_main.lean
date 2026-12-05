import Definitions.Def_Foundations_MerkleDamgard_Wrapper
import Theorems.Thm_Foundations_MerkleDamgard_cr_of_reduction

open SigabaNeo Foundations

theorem solution (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits : ℕ) (implh implMD : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hmd : MerkleDamgard.IsMD q k secBits implh implMD f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh)
    (hcr : CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh)
    (hQ : MerkleDamgard.PostSpec q k implh f Q)
    (hbits : 2 ^ secBits * MerkleDamgard.wrapFactor q k secBits implh Q ≤ 2 ^ k) :
    CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
      CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD :=
  Foundations.MerkleDamgard.cr_of_reduction q hq k secBits
    (MerkleDamgard.wrapFactor q k secBits implh Q) 0 implh implMD f hmd hwd hcr
    (fun A => ⟨MerkleDamgard.wrapper q k secBits implh Q A,
      MerkleDamgard.isReduction_wrapper q k secBits implh f Q hQ A,
      (MerkleDamgard.cost_wrapper_le q k secBits implh Q A).trans (Nat.le_add_right _ _)⟩)
    (by rw [Nat.add_zero]; exact hbits)
