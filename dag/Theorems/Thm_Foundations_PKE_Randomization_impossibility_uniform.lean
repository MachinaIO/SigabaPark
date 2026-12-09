import Definitions.Def_Foundations_PKERandomizationCost

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.Randomization
open scoped ENNReal

theorem Foundations.PKE.Randomization.impossibility_uniform : ∃ K d : ℕ, ∀ (p : Params) (I : Impl sig) (m₀ m₁ : W),
    Correct p I → (I.machine Alg.enc).Deterministic → IsMsg p m₀ → IsMsg p m₁ →
    m₀.length=m₁.length → m₀≠m₁ → SemanticallySecure p I →
    2^p.secBits ≤ K*(scale p I m₀.length)^d := by
  sorry
