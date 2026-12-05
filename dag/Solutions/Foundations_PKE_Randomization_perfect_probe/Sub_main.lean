import Definitions.Def_Foundations_PKERandomization

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.Randomization
open scoped ENNReal

theorem solution (p : Params) (I : Impl sig) {m₀ m₁ : W} (hc : Correct p I)
    (hd : (I.machine Alg.enc).Deterministic) (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁)
    (hlen : m₀.length=m₁.length) (hne : m₀≠m₁) (b : Bool) :
    oneChannelExp p I (ssOracle p I) false b (attacker p I m₀ m₁) = PMF.pure ([!b],true) := by
  exact Foundations.PKE.Randomization.game p I hc hd h₀ h₁ hlen hne b
