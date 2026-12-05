import Definitions.Def_Foundations_SealedTagSelection

open SigabaNeo Foundations Foundations.SealedTagSelection
open scoped ENNReal

theorem Foundations.SealedTagSelection.index_bound (Q : ℕ) (hQ : 0 < Q) (μ : PMF Trace)
    (v : SealedTagHybrid.Seen → List Bool → ℝ≥0∞) :
    ∃ j < Q, RejectionGuess.avg μ (trial Q none v) ≤ Q * RejectionGuess.avg μ (trial Q (some j) v) := by
  sorry
