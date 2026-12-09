import Definitions.Def_Foundations_MerkleDamgard_QPost
import Theorems.Thm_Foundations_MerkleDamgard_impl_exists_loop
import Theorems.Thm_Foundations_MerkleDamgard_cr_explicit_trunc

open SigabaNeo Foundations

theorem solution (q : MerkleDamgard.Params) (hq : q.Valid)
    (hn : 0 < q.chainLen) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh →
      2 ^ secBits * (MerkleDamgard.wrapFactor q k secBits implh (MerkleDamgard.MDQ.postQ q k implh) *
        (500000 * (MerkleDamgard.truncM q).cost)) ≤ 2 ^ k →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ C * CRHash.cost implh ^ 10 ∧
        CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
        CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  obtain ⟨C, hC⟩ := Foundations.MerkleDamgard.impl_exists_loop q hq hn k secBits
  refine ⟨C, fun implh f hc hwd hcr hb => ?_⟩
  obtain ⟨implMD, hmd, hcost⟩ := hC implh f hc hwd
  exact ⟨implMD, hmd, hcost, Foundations.MerkleDamgard.cr_explicit_trunc q hq k secBits implh
    implMD f (MerkleDamgard.MDQ.postQ q k implh) hmd hwd hcr
    (MerkleDamgard.MDQ.postSpecB_postQ q k hq hn implh f hc hwd) hb⟩
