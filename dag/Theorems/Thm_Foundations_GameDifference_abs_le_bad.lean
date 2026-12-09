import Definitions.Def_Foundations_Game

open Foundations

theorem Foundations.GameDifference.abs_le_bad {α : Type} (μ : PMF α) (W₀ W₁ Z : α → Prop)
    (agree : ∀ x ∈ μ.support, ¬ Z x → (W₀ x ↔ W₁ x)) :
    |prob μ W₀ - prob μ W₁| ≤ prob μ Z := by
  sorry
