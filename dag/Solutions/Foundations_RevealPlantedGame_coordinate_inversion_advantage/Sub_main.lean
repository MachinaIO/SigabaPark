import Definitions.Def_Foundations_RevealPlantedGame

open Foundations Foundations.RevealPlantedGame SigabaNeo Turing Foundations.RevealTapeDriver Foundations.RevealCoordinate
open Foundations.ThresholdFormulaLookup (Table lookup)

theorem solution (A : Machine 1) (N R : ℕ) (t : Table) (fit : Fits R t) (f : W → W)
    (hidden pre post y : W) (hy : y.length≤N) :
    ((A.runWith (logged (fun q => lookup q [] t)) (pre++MultiTapeTM.frame y++post) []).map (score f hidden y)) true
    ≤ (((inverter A N R t hidden pre post).run y).map (fun v => decide (f v=y))) true := by
  exact Foundations.RevealPlantedGame.advantage A N R t fit f hidden pre post y hy
