import Definitions.Def_Foundations_MerkleDamgard_Wrapper

open SigabaNeo Foundations

theorem solution (q : MerkleDamgard.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine)
    (hQ : MerkleDamgard.PostSpec q k implh f Q) (A : Machine) :
    MerkleDamgard.IsReduction q k secBits implh f A (MerkleDamgard.wrapper q k secBits implh Q A) ∧
      (MerkleDamgard.wrapper q k secBits implh Q A).cost ≤
        MerkleDamgard.wrapFactor q k secBits implh Q * A.cost :=
  ⟨MerkleDamgard.isReduction_wrapper q k secBits implh f Q hQ A,
    MerkleDamgard.cost_wrapper_le q k secBits implh Q A⟩
