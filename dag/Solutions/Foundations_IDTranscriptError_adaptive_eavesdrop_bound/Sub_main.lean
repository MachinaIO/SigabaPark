import Definitions.Def_Foundations_IDTranscriptError

open SigabaNeo Foundations Cslib
open Foundations.IDTranscriptError Foundations.SchnorrID Foundations.IDTranscript
open scoped ENNReal

/-- Accumulation of transcript sampling error in an adaptive identification experiment. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (sim : W → PMF W)
    (δ : ℝ≥0∞) (h : ∀ k∈(ID.gen p I).support,Close (transcript p I k.1 k.2) (sim k.1) δ)
    (event : Set (W × ID.GameState)) :
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event ≤
      (simulated p I sim A).toOuterMeasure event + A.time*δ := by
  exact Foundations.IDTranscriptError.experiment p I A sim δ h event
