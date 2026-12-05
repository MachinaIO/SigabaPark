import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem solution {α : Type} [Fintype α] (p q : PMF α) :
    IsGreatest (Set.range (fun S : Set α => |prob p (· ∈ S) - prob q (· ∈ S)|)) (dist p q) := by
  exact maximum_event p q
