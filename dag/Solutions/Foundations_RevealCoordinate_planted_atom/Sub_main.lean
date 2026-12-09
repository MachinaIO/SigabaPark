import Definitions.Def_Foundations_RevealCoordinate

open Foundations Foundations.RevealCoordinate SigabaNeo Turing Foundations.RevealTapeDriver
open Foundations.ThresholdFormulaLookup (Table lookup)

theorem solution (A : Machine 1) (N R : ℕ) (table : Table) (fit : Fits R table)
    (pre post y out : W) (hy : y.length≤N) (f : W → W) (log : List W)
    (agree : ∀ q∈log,f q=lookup q [] table) :
    (A.runWith (logged f) (pre++MultiTapeTM.frame y++post) []) (out,log) ≤
    ((planted A N R table pre post).run y) out := by
  exact Foundations.RevealCoordinate.plantedMass A N R table fit pre post y out hy f log agree
