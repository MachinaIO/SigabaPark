import Definitions.Def_Foundations_FSDispatchCost

open Foundations
open Cslib SigabaNeo FSRandomDispatch
open Foundations.FSDispatchCost

theorem solution  {ops : ℕ} (k : ℕ) (port : Fin ops) (A : Machine ops) :
    (machine k port A).cost≤(factor k*(factor k+1)+factor k)*A.cost := by
  apply FSDispatchCost.cost <;> assumption
