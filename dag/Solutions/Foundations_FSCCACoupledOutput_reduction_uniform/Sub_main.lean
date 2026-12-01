import Definitions.Def_Foundations_FSCCACoupledOutput

open Foundations
open Cslib SigabaNeo ROM FiatShamirROMParallelCCA FSCCASaved FSCCABatchResume FSElGamalPublicBatch
open scoped ENNReal
open Foundations.FSCCACoupledOutput

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ) :
    (coupled h p I b f A n).toOuterMeasure {r | ∃ i,r.2 i=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  apply FSCCACoupledOutput.bound <;> assumption
