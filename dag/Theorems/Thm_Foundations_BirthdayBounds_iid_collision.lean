import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.IID.Birthday

open Foundations Cslib.Probability.PMF

theorem Foundations.BirthdayBounds.iid_collision {α : Type} [Fintype α] (μ : PMF α) (k : ℕ) :
    let n : ℝ := Fintype.card α
    let col := prob (iid μ k) (fun samples => ¬ Function.Injective samples)
    (1 - Real.exp (-(k * (k-1) / (2*n))) ≤ col) ∧
    (min ((k : ℝ)*(k-1)/(4*n)) 0.63 ≤ col) := by
  sorry
