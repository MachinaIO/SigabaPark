import Definitions.Def_Foundations_Impl_DDHOT_WrapperLaw

/-! # Uniform DDH OT wrapper cost and instantiation of the sender-privacy reduction -/
namespace Foundations.DDHOT.Tape
open SigabaNeo ElGamalM.ElG
theorem wrapper_bound : ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams), P.Valid →
    ∀ (t : ℕ) (σ i j : Bool) (A : Machine), ∃ B : Machine,
      WrapperLaw P t σ i j A B ∧ B.cost ≤ K * (P.width + t + 1)^d * A.cost := by
  refine ⟨500000 * KM, 4, by norm_num [KM], ?_⟩
  intro P hv t σ i j A
  refine ⟨wrapper P t σ i j A, wrapper_law P hv t σ i j A, ?_⟩
  have h := Machine.cost_andThenLin_le_mul (wrapperPrep P t σ i j) A
  exact h.trans (by
    rw [Nat.mul_assoc 500000 KM]
    exact Nat.mul_le_mul_right A.cost (Nat.mul_le_mul_left 500000 (cost_wrapperPrep P t σ i j)))
end Foundations.DDHOT.Tape
