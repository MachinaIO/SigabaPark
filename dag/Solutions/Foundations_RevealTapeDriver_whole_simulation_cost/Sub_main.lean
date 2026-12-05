import Definitions.Def_Foundations_RevealTapeDriver

open Foundations Foundations.RevealTapeDriver SigabaNeo
open Foundations.ThresholdFormulaLookup (Table)

theorem solution (A : Machine 1) (R B : ℕ) (rows : Table) (h : ∀ z∈rows,z.1.length+z.2.length≤B) :
    (simulate A R rows).cost≤overhead A.time R (localCost A.time R rows.length B)*A.cost := by
  exact Foundations.RevealTapeDriver.cost A R B rows h
