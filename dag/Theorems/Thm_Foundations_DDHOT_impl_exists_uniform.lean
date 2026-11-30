import Definitions.Def_Foundations_Impl_DDHOT

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.impl_exists_uniform : ∃ K d : ℕ, ∀ (P : DLog.ZpParams), P.Valid → ∀ secBits t : ℕ,
    ∃ I : Impl OT.sig, Laws P secBits t I ∧ OT.cost I ≤ K * (P.width + secBits + t + 1)^d := by
  sorry
