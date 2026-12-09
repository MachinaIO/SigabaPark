import Definitions.Def_Foundations_RevealTapeDriver

open Foundations Foundations.RevealTapeDriver SigabaNeo Turing
open Foundations.ThresholdFormulaLookup (Table)

theorem solution (A : Machine 1) (N R : ℕ) (rows : Table) (fit : Fits R rows) (pre post y : W)
    (hy : y.length≤N) : (planted A N R rows pre post).run y =
    (A.runWith (host rows) (pre++MultiTapeTM.frame y++post) ()).map Prod.fst := by
  exact Foundations.RevealTapeDriver.plant A N R rows fit pre post y hy
