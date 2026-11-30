import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem solution {α : Type} [Fintype α] (p q : PMF α) (encode : α → List Bool) (A : Machine) :
    |A.acceptProb (p.map encode) - A.acceptProb (q.map encode)| ≤ dist p q := by
  exact machine_bound p q encode A
