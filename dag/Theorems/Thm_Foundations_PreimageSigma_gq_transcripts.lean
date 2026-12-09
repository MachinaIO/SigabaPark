import Definitions.Def_Foundations_PreimageSigmaProtocol

open Foundations.PreimageSigma

/-- Theorem 19.13. The RSA-root protocol on units has completeness, special soundness and exact special HVZK for a prime public exponent. -/
theorem Foundations.PreimageSigma.gq_transcripts (n e : ℕ) [NeZero n] (hp : e.Prime) :
    (gq n e).Correct ∧ (gq n e).Sound ∧ (gq n e).HVZK := by
  sorry
