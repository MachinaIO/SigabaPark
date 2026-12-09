import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem Foundations.FiniteDist.statistical_to_computational (b : ℕ) {α : Type} [Fintype α] (p q : PMF α)
    (encode : α → List Bool) (h : dist p q ≤ 1 / (2:ℝ)^b) (A : Machine) :
    IndistBits (b+b) A.cost (A.acceptProb (p.map encode)) (A.acceptProb (q.map encode)) := by
  sorry
