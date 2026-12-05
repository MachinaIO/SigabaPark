import Definitions.Def_Foundations_ROMPrefixBridge

open Foundations SigabaNeo ROMHashImpl ROMPrefixBridge

theorem solution (p : PRF.Params) :
    ROMPRF.cost (secretPrefix p) = prefixCap p + 2*p.outLen + 1298 ∧
    ROMPRF.WellFormed (bounds p) p (secretPrefix p) ∧
    (p.secBits ≤ p.keyLen → ROMPRF.Secure (bounds p) p (secretPrefix p)) ∧
    ∀ (A : Machine 2) (Q : ℕ), ROMPrefix.Budget p.keyLen p.inLen p.outLen Q A (PRF.paramsWord p) →
      |outputsOne (ROMPRF.experiment (bounds p) p (secretPrefix p) false A) -
        outputsOne (ROMPRF.experiment (bounds p) p (secretPrefix p) true A)| ≤ Q / (2:ℝ)^p.keyLen := by
  exact ⟨prefix_cost p,formed p,secure p,bound p⟩
