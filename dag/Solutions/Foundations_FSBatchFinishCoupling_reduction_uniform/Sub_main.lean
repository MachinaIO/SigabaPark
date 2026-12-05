import Definitions.Def_Foundations_FSBatchFinishCoupling

open Foundations
open SigabaNeo Cslib ROM FSCCASaved FSCCABatchResume FiatShamirROMParallelCCA
open FSCCAReplayRecords FSCCAPublicFinish FSElGamalPublicBatch Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
open Foundations.FSBatchFinishCoupling

theorem solution (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (f : Word → Word → Word → List Word → Option Word) (A : Machine 3) (n : ℕ) (batch : Word → (Fin A.time → Record) → Frames Word → Batch)
    (δ : ℝ≥0∞)
    (agree : ∀ x ∈ (FSCCAPublicFinish.draw h p I b f A n).support, (∀ i,missed (x.2.2 i)=false) →
      ∀ xs s k, x.2.1.1=.inr (xs,s,k) →
        CloseTo (decrypt h p I x.1.2 xs s.oracle) (batch x.1.1 x.2.2 x.2.1.2 xs s.oracle) δ) :
    CloseTo (game h p I b A (fun _ => decrypt h p I)) ((FSCCAPublicFinish.draw h p I b f A n).bind (FSCCAPublicFinish.simulated h p I b A batch))
      (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))+δ) := by
  apply FSBatchFinishCoupling.continuation <;> assumption
