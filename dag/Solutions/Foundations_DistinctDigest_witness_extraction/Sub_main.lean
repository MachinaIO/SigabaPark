import Definitions.Def_Foundations_DistinctDigestSearch

open SigabaNeo Cslib Foundations Foundations.DistinctDigest Foundations.DistinctDigestSampler Foundations.DistinctDigestSearch

theorem solution (n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (hM : 100*2^t ≤ 2^n) :
    let k := samples (2^t)
    let data := fun w => table H (decode k n w)
    (∀ w, (data w).length = k ∧ 2*(scan (data w)).2 ≤ k*(k-1) ∧
      ∀ a b, (scan (data w)).1 = some (a,b) → a ≠ b ∧ H a = H b) ∧
      (1/2 : ℝ) ≤ prob ((machine k n).run (unary (k*n))) (fun w => (scan (data w)).1.isSome = true) := by
  dsimp only
  constructor
  · intro w
    obtain ⟨_,hs,hl,hc⟩ := found H (decode (samples (2^t)) n w)
    exact ⟨hl,hc,hs⟩
  · have h := DistinctDigestSampler.probability n t H hM
    convert h using 2
    funext w
    exact propext (found H _).1
