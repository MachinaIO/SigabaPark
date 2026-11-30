import Definitions.Def_Foundations_DeterministicCounterSecurity

open SigabaNeo Foundations Foundations.DeterministicCounter Foundations.DeterministicCounter.Security Foundations.PRFOutputBlocks

theorem Foundations.DeterministicCounter.advantage_bound (u s w k n t : ℕ) (ht : t ≤ 2^n) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (PRPSwitch.bcParams w k n) E) (A : Machine 1) :
    let p := PRPSwitch.prfParams 0 k n
    let c := cipher u s p (PRPSwitch.prfImpl w 0 k n E) t ht
    let q := StreamCipher.params u k (t*n)
    ∃ b : Bool, |outputsOne (Cipher.ssExp q c false A) - outputsOne (Cipher.ssExp q c true A)| ≤
      2*bcAdv (PRPSwitch.bcParams w k n) E (branch u s w k n t ht A b) + (t:ℝ)^2/2^n ∧
      (branch u s w k n t ht A b).cost ≤
        Reduction.factor s p t (counters n t ht) *
        (StreamCipher.ReductionUniform.redK*(u+s+k+t*n+1)^StreamCipher.ReductionUniform.redD)*A.cost := by
  sorry
