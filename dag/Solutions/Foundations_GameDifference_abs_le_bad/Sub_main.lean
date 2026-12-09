import Definitions.Def_Foundations_Game

open Foundations

theorem solution {α : Type} (μ : PMF α) (W₀ W₁ Z : α → Prop)
    (agree : ∀ x ∈ μ.support, ¬ Z x → (W₀ x ↔ W₁ x)) :
    |prob μ W₀ - prob μ W₁| ≤ prob μ Z := by
  classical
  have finiteMass (s : Set α) : μ.toOuterMeasure s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ s)).trans
        ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)).le)
  have step (P Q : α → Prop) (h : ∀ x ∈ μ.support, ¬ Z x → P x → Q x) :
      prob μ P ≤ prob μ Q + prob μ Z := by
    have inc : {x | P x} ∩ μ.support ⊆ {x | Q x} ∪ {x | Z x} := by
      intro x hx
      by_cases hz : Z x
      · exact Or.inr hz
      · exact Or.inl (h x hx.2 hz hx.1)
    unfold prob
    rw [← ENNReal.toReal_add (finiteMass _) (finiteMass _)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteMass _, finiteMass _⟩)
    calc
      _ = μ.toOuterMeasure ({x | P x} ∩ μ.support) := by
        rw [μ.toOuterMeasure_apply_inter_support]
      _ ≤ _ := (μ.toOuterMeasure.mono inc).trans (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
  exact abs_le.mpr ⟨by linarith [step W₁ W₀ fun x hx hz => (agree x hx hz).mpr],
    by linarith [step W₀ W₁ fun x hx hz => (agree x hx hz).mp]⟩
