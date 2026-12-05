import Definitions.Def_Foundations_LinearSigma_Exact

open SigabaNeo Cslib

theorem Foundations.LinearSigma.odd_order_sampling_obstruction (M : Machine) (input : List Bool) (decode : List Bool → Fin 3) :
    let μ := (M.run input).map decode
    μ ≠ Probability.PMF.uniformOfFintype (Fin 3) ∧
      ¬ ∃ simulator : PMF (Fin 3), ∀ w : Fin 3, μ.map (· + w) = simulator := by sorry
