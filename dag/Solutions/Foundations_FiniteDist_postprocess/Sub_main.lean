import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem solution {α β : Type} [Fintype α] [Fintype β] (p q : PMF α) (f : α → β) :
    dist (p.map f) (q.map f) ≤ dist p q := by
  exact Cslib.Probability.PMF.dist_map_le ..
