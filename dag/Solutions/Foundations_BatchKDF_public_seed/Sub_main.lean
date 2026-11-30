import Definitions.Def_Foundations_Impl_BatchKDF

open SigabaNeo Foundations Cslib Cslib.Probability

theorem solution {K S T : Type} [Fintype K] [Fintype S] [Fintype T] [Nonempty T]
    (seed : PMF K) (H : K → S → T) (ε : ENNReal) (hH : IsUniversalHash seed H ε)
    (he : ε ≠ ⊤) (γ : ℝ) (ms : List (PMF S)) (hm : ∀ μ ∈ ms, ∀ x, (μ x).toReal ≤ γ)
    (test : K → List T → PMF Bool) :
    |((BatchKDF.experiment seed H false ms test) true).toReal -
      ((BatchKDF.experiment seed H true ms test) true).toReal| ≤
      ms.length * (Real.sqrt (Fintype.card T * (γ+ε.toReal)-1)/2) := by
  exact BatchKDF.advantage seed H ε hH he γ ms hm test
