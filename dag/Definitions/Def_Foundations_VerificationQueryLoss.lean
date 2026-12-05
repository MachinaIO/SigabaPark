import Definitions.Def_Foundations_VerificationQueryBound

/-! # Concrete success loss for verification-query simulation
The key-independent signing-only programs expose at most j signing calls when
they select external query j. The bound also covers zero-clock adversaries. -/
namespace Foundations.VerificationQueryLoss
open SigabaNeo Cslib VerificationReplay VerificationSelector VerificationQueryBound

theorem loss (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) (ε : ℝ) (hn : 0≤ε)
    (single : ∀ j < A.time, prob ((uniformWord p.keyLen).bind fun k =>
      test p I k (A.machine.runOracle A.time (MAC.paramsWord p)) [] j) (·=true) ≤ ε) :
    prob (MAC.vqExp p I A) (·=true) ≤ A.time * ε := by
  have h := (native_bound p I A).2
  rw [CarterWegman.prob_true]
  apply (ENNReal.le_ofReal_iff_toReal_le ((MAC.vqExp p I A).apply_ne_top true) (by positivity)).mp
  apply h.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range A.time, ENNReal.ofReal ε := by
      apply Finset.sum_le_sum
      intro j hj
      apply (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hn).mpr
      simpa only [CarterWegman.prob_true] using single j (Finset.mem_range.mp hj)
    _ = _ := by simp [ENNReal.ofReal_mul (Nat.cast_nonneg A.time)]

end Foundations.VerificationQueryLoss
