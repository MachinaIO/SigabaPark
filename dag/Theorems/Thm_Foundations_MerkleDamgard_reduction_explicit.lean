import Definitions.Def_Foundations_MerkleDamgard_Wrapper

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.reduction_explicit (q : MerkleDamgard.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine)
    (hQ : MerkleDamgard.PostSpec q k implh f Q) (A : Machine) :
    MerkleDamgard.IsReduction q k secBits implh f A (MerkleDamgard.wrapper q k secBits implh Q A) ∧
      (MerkleDamgard.wrapper q k secBits implh Q A).cost ≤
        MerkleDamgard.wrapFactor q k secBits implh Q * A.cost := by
  sorry
