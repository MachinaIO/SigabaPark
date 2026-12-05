import Definitions.Def_Foundations_AccumulatorBinding

open SigabaNeo Foundations Foundations.AccumulatorBinding

theorem solution (L E P : ℕ) (law : PMF (Instance L)) :
    (∀ A : Machine, (reduce L E P A).cost ≤ factor L E P * A.cost ∧
      advantage law A (fun z => doubleOpen L E P z.2) ≤
        advantage law (reduce L E P A) (fun z => root L P z.2)) ∧
    ∀ s k : ℕ, (∀ B : Machine, WinBits k B.cost (advantage law B (fun z => root L P z.2))) →
      (2 : ℝ)^s * factor L E P ≤ 2^k →
      ∀ A : Machine, WinBits s A.cost (advantage law A (fun z => doubleOpen L E P z.2)) := by
  exact ⟨fun A => ⟨reduce_cost L E P A, average L E P law A⟩,
    fun s k => bits L E P s k law⟩
