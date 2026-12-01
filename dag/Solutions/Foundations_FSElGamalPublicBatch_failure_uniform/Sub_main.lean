import Definitions.Def_Foundations_FSElGamalPublicBatch

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalPublicBatch Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : ROM.Word) (f : ROM.Word → ROM.Word → List ROM.Word → Option ROM.Word) (A : Machine 3) (s : Session) (n : ℕ) :
    (publicRun h p I b pk f A s n).toOuterMeasure {v | ∃ i, v i=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  exact FSElGamalPublicBatch.failure h p I b pk f A s n
