import Definitions.Def_Foundations_Impl_DDHOT_WrapperCost

open SigabaNeo Foundations Foundations.DDHOT

theorem solution : ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams), P.Valid →
    ∀ (t : ℕ) (σ i j : Bool) (A : Machine), ∃ B : Machine,
      WrapperLaw P t σ i j A B ∧ B.cost ≤ K * (P.width + t + 1)^d * A.cost := Tape.wrapper_bound
