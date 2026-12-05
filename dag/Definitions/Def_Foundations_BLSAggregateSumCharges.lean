import Definitions.Def_Foundations_Merkle_ProgramBounds
namespace Foundations.BLSAggregateTotal
open MerkleBounds
def powBudget (k d x : ℕ) := k*(x+1)^d
theorem budgetMono (k d : ℕ) : Monotone (powBudget k d) := fun a b h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)
theorem combined (k₁ d₁ k₂ d₂ k₃ d₃ : ℕ) : ∃ k e : ℕ, ∀ x : ℕ, x+powBudget k₁ d₁ x+powBudget k₃ d₃ x+3*powBudget k₂ d₂ x ≤ k*(x+1)^e := by
  have X : Poly id (id : ℕ → ℕ) := linear (by intro x;simp)
  have H (k d : ℕ) : Poly id (powBudget k d) := (const k).mul ((X.add (const 1)).pow d)
  let summ (x : ℕ) := x+powBudget k₁ d₁ x+powBudget k₃ d₃ x+3*powBudget k₂ d₂ x
  have S : Poly id summ := ((X.add (H ..)).add (H ..)).add ((const 3).mul (H ..))
  exact S
end Foundations.BLSAggregateTotal
