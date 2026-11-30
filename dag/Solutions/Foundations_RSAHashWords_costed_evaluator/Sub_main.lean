import Definitions.Def_Foundations_Impl_RSAHashWords

open Foundations.RSAHashWords

theorem solution : ∃ C : ℕ, ∀ L B sec e, (machine L B sec e).Deterministic ∧
    (machine L B sec e).time + (machine L B sec e).descLen ≤ C*(L+B+sec+e.size+1)^4 := by
  obtain ⟨C,h⟩ := cost_uniform
  exact ⟨C,fun L B sec e => ⟨det L B sec e,h L B sec e⟩⟩
