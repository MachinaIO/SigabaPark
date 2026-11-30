import Definitions.Def_Foundations_DistinctDigestSearch

open SigabaNeo Cslib Foundations Foundations.DistinctDigest Foundations.DistinctDigestSampler Foundations.DistinctDigestSearch

theorem Foundations.DistinctDigest.witness_extraction (n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (hM : 100*2^t ≤ 2^n) :
    let k := samples (2^t)
    let data := fun w => table H (decode k n w)
    (∀ w, (data w).length = k ∧ 2*(scan (data w)).2 ≤ k*(k-1) ∧
      ∀ a b, (scan (data w)).1 = some (a,b) → a ≠ b ∧ H a = H b) ∧
      (1/2 : ℝ) ≤ prob ((machine k n).run (unary (k*n))) (fun w => (scan (data w)).1.isSome = true) := by
  sorry
