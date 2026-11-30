import Definitions.Def_Foundations_PKEHeaderUniform

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderDriver

/-- Ordinary or single-challenge source CCA security transfers to the corresponding authenticated-header game with one polynomial bound independent of the parameters and adversary. -/
theorem Foundations.PKE.HeaderBudget.cca_security_uniform : ∃ K e : ℕ,∀ (p src : Params) (I : Impl sig) (D : ℕ) (A : Machine 2)
    (single : Bool), HeaderRelay.Domain p src D → Correct src I →
    (if single then OneCCASecure src I else CCASecure src I) →
    IndistBits src.secBits (K*(HybridRelay.viewCap p I+HybridRelay.viewCap src I+cost I+D+A.cost+1)^e)
      (outputsOne (HeaderExperiment.game p src I D single false A))
      (outputsOne (HeaderExperiment.game p src I D single true A)) := by
  sorry
