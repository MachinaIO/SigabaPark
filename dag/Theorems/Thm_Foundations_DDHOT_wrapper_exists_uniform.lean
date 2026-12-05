import Definitions.Def_Foundations_Impl_DDHOT_Reduction

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.wrapper_exists_uniform : ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams), P.Valid →
    ∀ (t : ℕ) (σ i j : Bool) (A : Machine), ∃ B : Machine,
      WrapperLaw P t σ i j A B ∧ B.cost ≤ K * (P.width + t + 1)^d * A.cost := by
  sorry
