import Definitions.Def_Foundations_IDRelay

open SigabaNeo Cslib Foundations Foundations.IDRelay Foundations.IDRelayTape Foundations.IDRelayGame
open scoped ENNReal

/-- Theorem 19.3. For every public transcript simulator, a uniformly bounded direct adversary reproduces the simulated experiment and incurs at most the eavesdropper clock times the per-transcript statistical defect. -/
theorem solution : ∃ K d : ℕ, ∀ (p : ID.Params) (I : Impl ID.sig) (M : Machine) (A : Machine 4),
    (adversary p I M A).cost ≤ K*(size p I M A+1)^d ∧
    ∀ δ : ℝ≥0∞, (∀ k∈(ID.gen p I).support, IDTranscriptError.Close
      (IDTranscript.transcript p I k.1 k.2) (M.run (input p k.1)) δ) →
      ∀ event : Set (W × ID.GameState),
        (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event ≤
        (ID.exp p I ID.Attack.direct (adversary p I M A)).toOuterMeasure event + A.time*δ := by
  obtain ⟨K,d,h⟩ := Foundations.IDRelay.uniform
  exact ⟨K,d,fun p I M A => ⟨h p I M A,fun δ hs event => security p I M A δ hs event⟩⟩
