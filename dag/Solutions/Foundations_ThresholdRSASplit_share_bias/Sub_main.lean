import Definitions.Def_Foundations_Impl_ThresholdRSASplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Foundations.ThresholdRSASplit

theorem solution (n d : ℕ) (hn : 0 < n) (test : ℤ → ℝ)
    (h : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |testShare n d test - testShare n 0 test| ≤ (d:ℝ) / n^2 := by
  let S := fun (k N : ℕ) => ∑ r ∈ Finset.range N, test ((r:ℤ)+1-k)
  have shift (k N : ℕ) : S (k+1) N - S k N =
      test (-(k:ℤ)) - test ((N:ℤ)-k) := by
    induction N with
    | zero => simp [S]
    | succ N ih =>
      simp only [S, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
      rw [show (N:ℤ)+1-(k+1) = N-k by ring]
      linarith
  have bound (k : ℕ) : |S k (n^2) - S 0 (n^2)| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := abs_sub_le (S (k+1) (n^2)) (S k (n^2)) (S 0 (n^2))
      rw [shift] at e
      have ends : |test (-(k:ℤ)) - test (((n^2:ℕ):ℤ)-k)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(h (-(k:ℤ))).1, (h (((n^2:ℕ):ℤ)-k)).2],
                    by linarith [(h (-(k:ℤ))).2, (h (((n^2:ℕ):ℤ)-k)).1]⟩
      simp only [Nat.cast_succ]
      linarith
  change |S d (n^2) / _ - S 0 (n^2) / _| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (bound d) (sq_nonneg _)
