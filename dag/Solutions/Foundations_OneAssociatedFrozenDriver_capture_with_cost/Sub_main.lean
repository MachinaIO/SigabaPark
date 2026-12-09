import Definitions.Def_Foundations_OneAssociatedFrozenDriver

open Foundations
open SigabaNeo Cslib RejectionCIPhase RejectionCIForward
open Foundations.OneAssociatedFrozenDriver

theorem solution {σ : Type} (O : Fin 2 × W → StateT σ PMF W) (A : Machine 2) (L j : ℕ)
    (limit : ∀ q u r,r∈(O q u).support → r.1.length≤L) (x : W) (u : σ) :
    (machine A L j).runWith O x u =
      (A.runWith (channel O) x (.inl j,u)).map fun r => ((output r.2.1).take A.time,r.2.2) := by
  exact OneAssociatedFrozenDriver.law O A L j limit x u
