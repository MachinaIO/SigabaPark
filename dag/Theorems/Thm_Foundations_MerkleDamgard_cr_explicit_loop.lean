import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.cr_explicit_loop (q : MerkleDamgard.Params) (hq : q.Valid)
    (hn : 0 < q.chainLen) (k secBits : ℕ) :
    ∃ C D : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh →
      2 ^ secBits * (D * CRHash.cost implh ^ 16) ≤ 2 ^ k →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ C * CRHash.cost implh ^ 10 ∧
        CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
        CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  sorry
