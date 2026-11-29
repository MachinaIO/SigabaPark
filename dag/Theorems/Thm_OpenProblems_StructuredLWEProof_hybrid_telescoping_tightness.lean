import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem OpenProblems.StructuredLWEProof.hybrid_telescoping_tightness
    (S : ℕ) (ε : ℚ) (hε : 0 ≤ ε) :
    ∃ h : Fin (S + 1) → ℚ,
      hybridChainBound S h ε ∧ |h (Fin.last S) - h 0| = (S : ℚ) * ε := by sorry
