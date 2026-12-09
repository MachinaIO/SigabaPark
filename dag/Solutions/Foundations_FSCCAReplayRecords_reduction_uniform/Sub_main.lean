import Definitions.Def_Foundations_FSCCAReplayRecords

open Foundations
open SigabaNeo Cslib ROM FSElGamalPublicBatch FSCCASaved FSCCABatchResume
open Cslib.Probability.PMF
open scoped ENNReal
open Foundations.FSCCAReplayRecords

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ) :
    (records h p I b f A n).toOuterMeasure {v | ∃ i,missed (v i)=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  apply FSCCAReplayRecords.bound <;> assumption
