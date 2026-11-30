import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.impl_exists_loop (q : MerkleDamgard.Params) (hq : q.Valid)
    (hn : 0 < q.chainLen) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ C * CRHash.cost implh ^ 10 := by
  sorry
