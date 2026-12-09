import Definitions.Def_Foundations_Mode_FactorsP

open SigabaNeo Foundations

/-- Uniform bound on the named CBC forwarding factor for either challenge bit. -/
theorem Foundations.CBC.reduction_factor_poly : ∃ K D : ℕ, ∀ (s k n L : ℕ) (b : Bool),
    CBCR.RB (CBC.params s k n L) b n L ≤
      K * (s+k+n+L+1)^D := by
  sorry
