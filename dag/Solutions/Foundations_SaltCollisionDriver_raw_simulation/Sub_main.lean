import Definitions.Def_Foundations_SaltCollisionDriver

open Foundations Foundations.SaltCollisionDriver SigabaNeo SaltedTargetRelay

theorem solution {τ : Type} (g : Setup) (O : Fin 1 × W → StateT τ PMF W) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x : W) (u : τ) :
    (machine g A j).runWith O x u = (A.runWith (joint g O) x (schedule j 0,u)).map fun z => (z.1,z.2.2) := by
  exact Foundations.SaltCollisionDriver.run g O A j ht hj x u
