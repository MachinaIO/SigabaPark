import Definitions.Def_Foundations_DistinctDigestSampler

open SigabaNeo Cslib Foundations Foundations.DistinctDigest Foundations.DistinctDigestSampler

theorem Foundations.DistinctDigest.sample_machine (n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (hM : 100*2^t ≤ 2^n) :
    let k := samples (2^t)
    let B := machine k n
    B.cost = k*n+31 ∧
      (1/2 : ℝ) ≤ prob (B.run (unary (k*n))) (fun w => collision H (decode k n w)) := by
  sorry
