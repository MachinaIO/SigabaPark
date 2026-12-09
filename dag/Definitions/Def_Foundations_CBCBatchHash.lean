import Definitions.Def_Foundations_ECBCSharp
import Definitions.Def_Foundations_ECBCTwoRates

/-! # The CBC part of Corollary 7.5, equation (7.10)
A key-independent batch can have random size at most Q. When there is no
unused common suffix block, the printed collision allowance is at least one. -/
namespace Foundations.CBCBatchHash
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
theorem sat {n L Q : ℕ} (full : 2^n ≤ L*Q) :
    1 ≤ (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n) := by
  have pos : 0<Q := by
    cases Q with
    | zero => simp at full
    | succ => omega
  have h : (2:ℝ)^n ≤ (L:ℝ)*Q := by exact_mod_cast full
  have q : (1:ℝ)≤Q := by exact_mod_cast pos
  apply (le_div_iff₀ (by positivity)).2
  push_cast
  nlinarith [sq_nonneg ((Q:ℝ)*((L:ℝ)+1)-1)]
end Foundations.CBCBatchHash
