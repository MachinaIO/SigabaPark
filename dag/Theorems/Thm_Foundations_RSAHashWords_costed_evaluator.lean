import Definitions.Def_Foundations_Impl_RSAHashWords

open Foundations.RSAHashWords

theorem Foundations.RSAHashWords.costed_evaluator : ∃ C : ℕ, ∀ L B sec e, (machine L B sec e).Deterministic ∧
    (machine L B sec e).time + (machine L B sec e).descLen ≤ C*(L+B+sec+e.size+1)^4 := by
  sorry
