import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

theorem solution (pM : MAC.Params) (pF : PRF.Params)
    (k : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (A : Machine 1) :
    ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF k eps) pF hImpl A B ∧
      B.cost ≤ (CWR.Tape.polyFactor 1 * (CWR.Tape.inputSize pM { pF with secBits := 0 } k eps + 1)^86) *
        (UHF.cost hImpl + 1)^6 * A.cost := by
  refine ⟨CWR.Tape.machB pM pF k eps hImpl A,
    CWR.Tape.reductionLaw_machB pM pF k eps hImpl A,
    (CWR.Tape.cost_machB_le pM pF k eps hImpl A).trans ?_⟩
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (CWR.Tape.KB_le pM pF k eps).trans (CWR.Tape.growth.bound _)
