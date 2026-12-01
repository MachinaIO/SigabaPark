import Definitions.Def_Foundations_ThresholdBLSVictimTape

open Foundations
open Foundations.ThresholdBLSVictimTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib NumberKit

theorem solution (w n : ℕ) : (machine w n).cost≤1000000000000000000*
    ((w+n+n*w)+(4*w+2*n+4+n*(4*w+10))+10)^3 := by
  apply Foundations.ThresholdBLSVictimTape.cost <;> assumption
