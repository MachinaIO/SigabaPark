import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem solution
    (S : ℕ) (ε : ℚ) (hε : 0 ≤ ε) :
    ∃ h : Fin (S + 1) → ℚ,
      hybridChainBound S h ε ∧ |h (Fin.last S) - h 0| = (S : ℚ) * ε := by
  refine ⟨fun i => (i.val : ℚ) * ε, ?_, ?_⟩
  · intro i
    simp [Fin.val_succ, add_mul, abs_of_nonneg hε]
  · simp [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg S) hε)]
