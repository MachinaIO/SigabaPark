import Definitions.Def_Foundations_ThresholdBLSDimensionTape

open Foundations Foundations.ThresholdBLSDimensionTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
open ThresholdBLSSource

theorem solution (N D B L : ℕ) (entry : ℕ → ℕ → W) (h : ∀ n≤N,∀ d≤D,(entry n d).length≤L) :
    (machine N D B entry).cost≤GGMHM.KM*(B+4*(8*(B+1)+2)+size N D L+2)^2 := by
  apply Foundations.ThresholdBLSDimensionTape.cost <;> assumption
