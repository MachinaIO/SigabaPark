import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.reduction_exists (q : MerkleDamgard.Params) (hq : q.Valid)
    (k secBits : ℕ) (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : MerkleDamgard.CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh) :
    ∃ F c : ℕ, ∀ A : Machine, ∃ B : Machine,
      MerkleDamgard.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c := by
  sorry
