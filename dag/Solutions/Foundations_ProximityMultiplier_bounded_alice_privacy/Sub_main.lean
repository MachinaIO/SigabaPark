import Definitions.Def_Foundations_ProximityMultiplier

open Foundations SigabaNeo Cslib Foundations.ProximityMultiplier Cslib.Probability.PMF

theorem solution {K : Type} (P w T t : ℕ) [Fact P.Prime] (hw : 2*P ≤ 2^w)
    (cnt : Fin t → ℕ) (derive : K → ProximityPartyViews.Masks P t) (k : K)
    (a b d : Fin t → ZMod P) (he : ∀ i, a i = b i ↔ a i = d i)
    (test : K × (Fin t → ℕ × ZMod P × ZMod P × Bool) → Bool) :
    let D := pi fun _ : Fin t => draw P T
    dist (D.map (test ∘ ProximityPartyViews.aliceView cnt derive a b k))
      (D.map (test ∘ ProximityPartyViews.aliceView cnt derive a d k)) ≤
        2*(t*((2^T%P:ℕ):ℝ)/(2:ℝ)^T) := by
  exact ProximityMultiplier.alice_bias P w T t hw cnt derive k a b d he test
