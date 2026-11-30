import Definitions.Def_Foundations_Mode_FactorsP

open SigabaNeo Foundations

/-- Uniform bound on the named CTR forwarding factor for either challenge bit. -/
theorem Foundations.CTR.reduction_factor_poly : ∃ K D : ℕ, ∀ (s k n m L : ℕ) (b : Bool),
    CTRR.RB (CTR.params s k m L) b n m L ≤
      K * (s+k+n+m+L+1)^D := by
  sorry
