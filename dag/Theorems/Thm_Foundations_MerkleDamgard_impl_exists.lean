import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.impl_exists (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits : ℕ) (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : MerkleDamgard.CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh) :
    ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f := by
  sorry
