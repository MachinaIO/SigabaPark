import Definitions.Def_Foundations_MerkleDamgard_Wrapper

open SigabaNeo Foundations

theorem solution (q : MerkleDamgard.Params) (_hq : q.Valid)
    (k secBits : ℕ) (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (_hc : MerkleDamgard.CompressesBy q k implh f)
    (_hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh) :
    ∃ F c : ℕ, ∀ A : Machine, ∃ B : Machine,
      MerkleDamgard.IsReduction q k secBits implh f A B ∧ B.cost ≤ F * A.cost + c := by
  obtain ⟨Q, -, hQ⟩ := MerkleDamgard.exists_postSpec q k implh f
  exact ⟨MerkleDamgard.wrapFactor q k secBits implh Q, 0, fun A =>
    ⟨MerkleDamgard.wrapper q k secBits implh Q A,
      MerkleDamgard.isReduction_wrapper q k secBits implh f Q hQ A,
      (MerkleDamgard.cost_wrapper_le q k secBits implh Q A).trans (Nat.le_add_right _ _)⟩⟩
