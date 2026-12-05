import Definitions.Def_Foundations_RainbowTable
import Definitions.Def_Foundations_Impl_CarterWegman
import Mathlib.Algebra.Order.Chebyshev

/-! # Coverage of rainbow chains in terms of repeated positions

Boneh–Shoup v0.6, §18.7. A second-moment bound counts distinct words
represented by an actual chain table. It uses every retained position,
including repetitions across rows and at different columns.
-/
namespace Foundations.RainbowTableMultiplicity
open RainbowTable

def positions (step : ℕ → Word → Word) (starts : List Word) (t : ℕ) :=
  starts.flatMap (fun w => cells step w 0 t)

def energy (xs : List Word) : ℕ := ∑ w ∈ xs.toFinset, (xs : Multiset Word).count w ^ 2

theorem distinct_bound (xs : List Word) : xs.length^2 ≤ xs.toFinset.card * energy xs := by
  have total := Multiset.toFinset_sum_count_eq (xs : Multiset Word)
  have total' : ∑ w ∈ xs.toFinset, (xs : Multiset Word).count w = xs.length := by simpa only [List.toFinset_coe,Multiset.coe_card] using total
  rw [← total']
  exact sq_sum_le_card_mul_sum_sq

theorem width_cells (n : ℕ) (step : ℕ → Word → Word)
    (hw : ∀ i w, w.length=n → (step i w).length=n) (i : ℕ) (x : Word) (hx : x.length=n)
    (t : ℕ) : ∀ w ∈ cells step x i t, w.length=n := by
  induction t generalizing i x with
  | zero => simp [cells]
  | succ t ih =>
    intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact hx
    · exact ih _ _ (hw i x hx) _ h

end Foundations.RainbowTableMultiplicity
