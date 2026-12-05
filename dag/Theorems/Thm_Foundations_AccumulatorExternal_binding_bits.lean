import Definitions.Def_Foundations_AccumulatorExternal

open SigabaNeo Foundations Foundations.AccumulatorExternal Foundations.AccumulatorBinding

theorem Foundations.AccumulatorExternal.binding_bits (L E P M : ℕ) (h : List Bool → ℕ) (H : Machine)
    (hh : AccumulatorRaw.HashSpec P M h H) (law : PMF (Instance L)) :
    (∀ A : Machine, (solver L E P M H A).cost ≤ overhead L E P M H.cost * A.cost ∧
      advantage law A (fun z => wins L E M h z.2) ≤
        advantage law (solver L E P M H A) (fun z => root L P z.2)) ∧
    ∀ s k : ℕ, (∀ B : Machine, WinBits k B.cost (advantage law B (fun z => root L P z.2))) →
      (2 : ℝ)^s * overhead L E P M H.cost ≤ 2^k →
      ∀ A : Machine, WinBits s A.cost (advantage law A (fun z => wins L E M h z.2)) := by
  sorry
