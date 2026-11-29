import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem AdvancedEncryption.WE.RefutationHybrid.hybrid_telescoping (T : ℕ)
    (p : Fin (T + 1) → ℝ) (ε : ℝ)
    (hstep : ∀ i : Fin T, |p i.castSucc - p i.succ| ≤ ε) :
    |p ⟨0, Nat.zero_lt_succ T⟩ - p ⟨T, Nat.lt_succ_self T⟩| ≤ (T : ℝ) * ε := by sorry
